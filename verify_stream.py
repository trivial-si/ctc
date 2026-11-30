#!/usr/bin/env python3
"""Solve the formulas for N vertices and check every proof while the solver writes it.

usage:  python3 verify_stream.py FORMULADIR WORKERS OUTDIR N [N ...]

FORMULADIR/nN/NAME.cnf are the formulas (written by `lean/formula/.lake/build/bin/formula write
FORMULADIR N`, or by `python3 formulas.py -o FORMULADIR N`; the two programs write the same files).
For every case with N vertices:

  1. the solver CaDiCaL solves the formula file and writes its proof in the LRAT format into a
     pipe (SOLVER says which CaDiCaL: the program that comes with Lean, or one of PySAT);
  2. `streamcheck N NAME -` (lean/formula) reads the proof from the pipe step by step.  It builds
     the formula of the case inside the Lean program, without reading any formula file, and performs
     every step with the functions of the LRAT checker of Lean's standard library;
  3. on its way the proof is also stored, compressed, as OUTDIR/nN/NAME.lrat.zst, and its SHA-256
     digest (of the uncompressed proof) is recorded.

By the theorem `Thrackle.no_pattern_of_steps` (lean/formula/ThrackleFormula/Stream.lean), the
verdict VERIFIED of step 2 means: no abstract pattern on the graph of the case, with its rotation
system, satisfies conditions (K) and (T) as they are stated in lean/formula/ThrackleFormula/Spec.lean.
The formula file and the solver only serve to produce the proof; nothing depends on them.

Compared with verify.py and lean_check.py there is no DRAT-trim (the solver writes the final format
itself) and no large memory need (the checker keeps only the clauses in use, not the proof).

The log OUTDIR/stream_N.txt has one line per case and ends with
"N=...: ... formulas, without a verified proof: 0" if all went well.  OUTDIR/stream_N.sha256 has the
full digests.  Cases already logged as verified are skipped when the run is started again.

Environment:
    SOLVER       `cli` (default): the program CADICAL, version 2.1 or later, which reads the formula
                 file itself; `cadical195` or `cadical300`: the CaDiCaL 1.9.5 or 3.0.0 of PySAT, run
                 by solve_lrat.py with the Python that runs this program (it then needs python-sat)
    CADICAL      for SOLVER=cli; default: the `cadical` next to the Lean of lean/formula/lean-toolchain
    STREAMCHECK  default lean/formula/.lake/build/bin/streamcheck
    CPUS         processor numbers, separated by commas; each worker binds its solver to one of them
                 (default: no binding).  HELPER_CPUS: where the other programs of a job run.
    KEEP         1 (default): store the compressed proofs; 0: do not.  KEEP_MAX_MB: a stored proof
                 larger than this is removed once it is verified (it stays if it was rejected)
    ONLY         names of cases, separated by commas; the other cases are left for a later run
    ORDER        a file with names of cases, one per line: the order in which they are started
                 (meant for starting the cases first that are expected to take longest)
    SKIP         a file with names of cases that another machine has verified; a case named in it
                 is not started here and is logged as `verified elsewhere`
                 Both files are read again whenever a worker becomes free, so they can be changed
                 while the run goes on.
"""
import glob, hashlib, os, subprocess, sys, threading, time
from multiprocessing import Pool, Queue
from thrackle import graphs

HERE = os.path.dirname(os.path.abspath(__file__))


def default_cadical():
    with open(os.path.join(HERE, "lean", "formula", "lean-toolchain")) as f:
        tool = f.read().strip().replace("/", "--").replace(":", "---")
    hits = glob.glob(os.path.expanduser(f"~/.elan/toolchains/{tool}/bin/cadical"))
    return hits[0] if hits else "cadical"


SOLVER = os.environ.get("SOLVER", "cli")
CADICAL = os.environ.get("CADICAL") or default_cadical()
STREAMCHECK = os.environ.get("STREAMCHECK", os.path.join(HERE, "lean", "formula", ".lake", "build", "bin", "streamcheck"))
KEEP = os.environ.get("KEEP", "1") != "0"
KEEP_MAX_MB = float(os.environ.get("KEEP_MAX_MB", "inf"))
ONLY = set(filter(None, os.environ.get("ONLY", "").split(",")))
SKIP = os.environ.get("SKIP")
ELSEWHERE = "verified elsewhere"
HELPER_CPUS = os.environ.get("HELPER_CPUS", "")
GOOD = "VERIFIED(steps)"
ACCEPTED = "s VERIFIED (every step accepted by Thrackle.Stream.State.step, empty clause derived for Thrackle.formulaOf)"
cpu = None          # the processor of this worker


def take_cpu(queue):
    global cpu
    if queue is not None: cpu = queue.get()


def sha256_of_file(path, chunk=1 << 22):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for block in iter(lambda: f.read(chunk), b""): h.update(block)
    return h.hexdigest()


def names_in(path):
    if not path or not os.path.exists(path): return []
    with open(path) as f: return f.read().split()


def feed(N, todo, fdir, outdir, free):
    """Hands out the cases one by one, each when a worker is free (`free` is released for every
    result), so that the files ORDER and SKIP are looked at as late as possible."""
    left = list(todo)
    while left:
        free.acquire()
        rank = {name: i for i, name in enumerate(names_in(os.environ.get("ORDER")))}
        left.sort(key=lambda tag: rank.get(tag, len(rank)))          # stable: unnamed cases keep their order
        yield N, left.pop(0), fdir, outdir


def run(job):
    N, tag, fdir, outdir = job
    cnf = os.path.join(fdir, f"n{N}", tag + ".cnf")
    if tag in names_in(SKIP):
        return tag, ELSEWHERE, sha256_of_file(cnf), "-" * 16, f"named in {os.path.basename(SKIP)}"
    d = os.path.join(outdir, f"n{N}")
    stored, tmp = os.path.join(d, tag + ".lrat.zst"), os.path.join(d, tag + ".lrat.zst.part")
    solver_out = os.path.join(d, tag + ".solver.txt")
    bind = ["taskset", "-c", str(cpu)] if cpu is not None else []
    side = ["taskset", "-c", HELPER_CPUS] if HELPER_CPUS else []
    pipes = [os.pipe() for _ in range(4)]           # solver -> tee -> (checker, zstd, sha256sum)
    (r1, w1), (r2, w2), (r3, w3), (r4, w4) = pipes
    copies = [f"/dev/fd/{w4}"] + ([f"/dev/fd/{w3}"] if KEEP else [])
    t0 = time.time()
    with open(solver_out, "w") as so:
        if SOLVER == "cli":
            solver = subprocess.Popen(bind + [CADICAL, "--lrat", "-q", cnf, f"/dev/fd/{w1}"], pass_fds=(w1,),
                                      stdout=so, stderr=subprocess.STDOUT)
            tee = subprocess.Popen(side + ["tee", "-p"] + copies, stdin=r1, stdout=w2, pass_fds=(w3, w4),
                                   stderr=subprocess.DEVNULL)
        else:
            # PySAT wants a file open for reading and writing, so the proof goes through a named pipe
            fifo = os.path.join(d, tag + ".pipe")
            if os.path.exists(fifo): os.remove(fifo)
            os.mkfifo(fifo)
            solver = subprocess.Popen(bind + [sys.executable, os.path.join(HERE, "solve_lrat.py"), SOLVER, cnf, fifo],
                                      stdout=so, stderr=subprocess.STDOUT)
            tee = subprocess.Popen(side + ["sh", "-c", 'exec tee -p "$@" < "$0"', fifo] + copies, stdout=w2,
                                   pass_fds=(w3, w4), stderr=subprocess.DEVNULL)
    numbering = [] if SOLVER == "cli" else ["api"]
    check = subprocess.Popen(side + [STREAMCHECK, str(N), tag, "-"] + numbering, stdin=r2, stdout=subprocess.PIPE, text=True)
    zst = subprocess.Popen(side + ["zstd", "-q", "-f", "-3", "-o", tmp], stdin=r3) if KEEP else None
    sha = subprocess.Popen(side + ["sha256sum"], stdin=r4, stdout=subprocess.PIPE, text=True)
    for r, w in pipes: os.close(r); os.close(w)
    out = check.communicate()[0]
    if check.returncode != 0 and solver.poll() is None: solver.kill()      # a rejected step: no need to go on
    code = solver.wait(); tee.wait()
    if SOLVER != "cli" and os.path.exists(fifo): os.remove(fifo)
    digest = sha.communicate()[0].split()[0]
    if zst is not None: zst.wait()
    t1 = time.time()
    if code == 20 and ACCEPTED in out: verdict = GOOD
    elif code == 10: verdict = "SATISFIABLE(solver)"
    elif code == 20: verdict = "NOT VERIFIED (Lean)"
    else: verdict = f"NO ANSWER (solver exit {code})"
    info = {}
    for line in out.splitlines():
        if "bytes read" in line:
            w = line.replace(",", "").split()
            info["added"] = w[w.index("clauses") - 1]; info["bytes"] = int(w[w.index("bytes") - 1])
    with open(os.path.join(d, tag + ".check.txt"), "w") as f: f.write(out)
    kept = 0
    if zst is not None and os.path.exists(tmp):
        if verdict.startswith("NOT VERIFIED") or (verdict == GOOD and os.path.getsize(tmp) <= KEEP_MAX_MB * 1048576):
            os.replace(tmp, stored); kept = os.path.getsize(stored)
        else: os.remove(tmp)
    if verdict == GOOD: os.remove(solver_out)       # it holds nothing but "s UNSATISFIABLE"
    text = f"solve+check {t1 - t0:.0f}s, proof {info.get('bytes', 0) / 1048576:.0f} MB, " \
           f"{info.get('added', '?')} clauses added"
    if kept: text += f", stored {kept / 1048576:.0f} MB"
    return tag, verdict, sha256_of_file(cnf), digest, text


if __name__ == "__main__":
    if len(sys.argv) < 5: sys.exit(__doc__)
    fdir, workers, outdir = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    cpus = [c for c in os.environ.get("CPUS", "").split(",") if c]
    if cpus and len(cpus) < workers: sys.exit(f"CPUS names {len(cpus)} processors for {workers} workers")
    if SOLVER == "cli":
        version = subprocess.run([CADICAL, "--version"], capture_output=True, text=True).stdout.strip()
    else:
        import pysat
        version = {"cadical195": "1.9.5", "cadical300": "3.0.0"}[SOLVER] + f" of PySAT {pysat.__version__}"
    for N in (int(a) for a in sys.argv[4:]):
        os.makedirs(os.path.join(outdir, f"n{N}"), exist_ok=True)
        path = os.path.join(outdir, f"stream_{N}.txt")
        done = set()
        if os.path.exists(path):
            with open(path) as f:
                done = {line.split()[0] for line in f if f" {GOOD} " in line}
        tags = [tag for tag, n, edges, rot in graphs.instances(N)]
        todo = [tag for tag in tags if tag not in done and (not ONLY or tag in ONLY)]
        left = len(tags) - len(done) - len(todo)
        queue = None
        if cpus:
            queue = Queue()
            for c in cpus[:workers]: queue.put(c)
        with open(path, "a") as log, open(os.path.join(outdir, f"stream_{N}.sha256"), "a") as sums:
            print(f"N={N}: {len(tags)} formulas ({len(done)} already verified, {len(todo)} to do"
                  + (f", {left} left for a later run" if left else "") + f"); solver CaDiCaL {version} writing LRAT, "
                  f"checked step by step by streamcheck, which makes the formula itself; an answer counts when it is {GOOD}",
                  file=log, flush=True)
            bad = other = 0
            free = threading.Semaphore(workers)
            with Pool(workers, initializer=take_cpu, initargs=(queue,)) as pool:
                for tag, verdict, h1, h2, text in pool.imap_unordered(run, feed(N, todo, fdir, outdir, free)):
                    free.release()
                    bad += verdict not in (GOOD, ELSEWHERE)
                    other += verdict == ELSEWHERE
                    print(f"{tag:28s} {verdict:20s} cnf {h1[:16]} proof {h2[:16]}  [{text}]", file=log, flush=True)
                    if verdict != ELSEWHERE:
                        print(f"{h1}  n{N}/{tag}.cnf\n{h2}  n{N}/{tag}.lrat", file=sums, flush=True)
            notes = [f"{left} of them not yet examined"] if left else []
            if other: notes.append(f"{other} of them left to another machine: see stream_summary.py")
            print(f"N={N}: {len(tags)} formulas, without a verified proof here: {bad + left + other}"
                  + (f" ({'; '.join(notes)})" if notes else ""), file=log, flush=True)
