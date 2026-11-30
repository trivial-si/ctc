#!/usr/bin/env python3
"""Solve the formulas for N vertices and check every answer twice.

usage:  python3 verify.py N WORKERS OUTDIR

For every figure-eight, dumbbell and theta graph without a 4-cycle on N vertices and each of its two
rotation systems (thrackle/graphs.py):

  1. the formula is written to OUTDIR/TAG.cnf                         (thrackle/formula.py);
  2. CaDiCaL (through PySAT) solves it and writes a certificate, a DRAT proof, to OUTDIR/TAG.drup;
  3. drat-trim checks the certificate, admitting only steps that follow by unit propagation
     (option -U), and writes it again in the LRAT format;
  4. the LRAT checker of the Lean library (lean/lratcheck) checks that.

An answer counts only with the verdict VERIFIED+LEAN.  The log OUTDIR/sweep_N_proofs.txt has one
line per formula, with the first 16 hexadecimal digits of the SHA-256 digests of formula and
certificate, and ends with "answers without a verified proof: 0" if all went well.  The run can be
interrupted and started again: formulas already logged as VERIFIED+LEAN are skipped.

A formula that has a solution is reported as "SAT" and the solution is saved as TAG.model.json.
That would not yet be a thrackle: the conditions are necessary, not sufficient.

Needs: Linux, Python 3 with the package python-sat, and the two checkers (see README.md).  Where
they are:
    DRAT_TRIM   default tools/drat-trim
    LRATCHECK   default lean/lratcheck/.lake/build/bin/lratcheck
Other settings (environment): SOLVER (default cadical195, CaDiCaL 1.9.5), BIG_MB and BIG_SLOTS
(at most BIG_SLOTS certificates larger than BIG_MB megabytes are checked at the same time; defaults
300 and 3), LEAN_WAIT (seconds a Lean check waits for free memory before it is postponed to the end
of the run; default 1800).

Memory, measured on certificates for 14 vertices: drat-trim needs 4 to 5 times the size of the
certificate, the LRAT file is 4 to 5.5 times that size, and the Lean checker needs about 5 times the
size of the LRAT file (6.3 GB for a certificate of 297 MB).  Time: seconds up to 9 vertices, 4
minutes of processor time for 10 vertices, 1 hour for 12, 6 hours for 13, 25 hours for 14.
"""
import ctypes, fcntl, hashlib, json, os, subprocess, sys, tempfile, time
from multiprocessing import Pool
from thrackle import graphs
from thrackle.formula import formula, dimacs, sha256_of_file

HERE = os.path.dirname(os.path.abspath(__file__))
SOLVER = os.environ.get("SOLVER", "cadical195")
DRAT = os.environ.get("DRAT_TRIM", os.path.join(HERE, "tools", "drat-trim"))
LEAN = os.environ.get("LRATCHECK", os.path.join(HERE, "lean", "lratcheck", ".lake", "build", "bin", "lratcheck"))
BIG_MB = float(os.environ.get("BIG_MB", "300"))
BIG_SLOTS = int(os.environ.get("BIG_SLOTS", "3"))
LEAN_WAIT = float(os.environ.get("LEAN_WAIT", "1800"))
GOOD = "VERIFIED+LEAN"


def save_certificate(solver, path, chunk=1 << 24):
    """Copies the solver's proof file to `path`, completely.  Returns True if it is in binary format.

    PySAT hands the solver a temporary file opened as a buffered C stream and never flushes or
    closes it, so the last one or two kilobytes of every proof stay in memory and
    `Solver.get_proof()` returns a truncated proof.  (A truncated proof that a checker accepts is
    still valid, but about one in six is rejected.)  So: flush all C streams of the process, then
    copy the file byte by byte.

    The stream that is never closed has a second consequence.  When a solver is shut down it writes
    some more bytes, which stay in that stream; if the same process then solves another formula,
    the next flush sends them to the proof file of that formula (the file descriptor number is
    used again), after the end of its proof.  That is harmless, but it makes the file depend on
    what the process did before.  Therefore every formula is solved in a process of its own
    (`maxtasksperchild=1` below)."""
    prf = solver.solver.prfile
    ctypes.CDLL(None).fflush(None)
    fd, off, binary = prf.fileno(), 0, False
    with open(path, "wb") as f:
        while True:
            buf = os.pread(fd, chunk, off)
            if not buf: break
            if off == 0: binary = b"\0" in buf[:4096]       # a text proof contains no NUL byte
            f.write(buf)
            off += len(buf)
    return binary


def big_slot(outdir):
    """Blocks until one of the BIG_SLOTS lock files is free; returns the open, locked file."""
    while True:
        for i in range(BIG_SLOTS):
            f = open(os.path.join(outdir, "lrat_tmp", f"big{i}.lock"), "w")
            try:
                fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
                return f
            except OSError:
                f.close()
        time.sleep(2)


def wait_for_memory(need_gb, limit_s=6 * 3600):
    """Waits until that much memory is available (Linux: /proc/meminfo), at most limit_s seconds."""
    t0 = time.time()
    while True:
        try:
            with open("/proc/meminfo") as f:
                avail = next(int(line.split()[1]) for line in f if line.startswith("MemAvailable")) / 1048576
        except (OSError, StopIteration):
            return True                                     # no such file: do not wait
        if avail >= need_gb: return True
        if time.time() - t0 >= limit_s: return False
        time.sleep(20)


def lean_check(cnf_path, lrat_path):
    out = subprocess.run([LEAN, cnf_path, lrat_path], capture_output=True, text=True).stdout
    return "s VERIFIED (Std.Tactic.BVDecide.LRAT.check returned true)" in out


def run(job):
    tag, n, edges, rot, outdir = job
    from pysat.solvers import Solver
    tempfile.tempdir = os.path.abspath(os.path.join(outdir, "tmp"))    # the solver's proof file goes here
    t0 = time.time()
    cnf, S, O = formula(n, edges, rot)
    cnf_path = os.path.join(outdir, tag + ".cnf")
    with open(cnf_path, "w") as f:
        f.write(dimacs(cnf))
    s = Solver(name=SOLVER, bootstrap_with=cnf.clauses, with_proof=True)
    answer = s.solve()
    t1 = time.time()
    if answer:
        # (cnf.lit of an unknown that occurs in no clause would give it a new number here; harmless)
        model = set(s.get_model())
        with open(os.path.join(outdir, tag + ".model.json"), "w") as f:
            json.dump({"n": n, "edges": [list(e) for e in edges], "rot": {str(v): list(c) for v, c in rot.items()},
                       "sign_true": [list(key) for key, v in S.items() if cnf.lit(v) in model],
                       "order_true": [list(key) for key, v in O.items() if cnf.lit(v) in model]}, f)
        s.delete()
        return tag, "SAT", "", "", f"solve {t1 - t0:.0f}s"
    proof_path = os.path.join(outdir, tag + ".drup")
    binary = save_certificate(s, proof_path)
    s.delete()
    mb = os.path.getsize(proof_path) / 1048576
    slot = big_slot(outdir) if mb > BIG_MB else None
    if slot is not None: wait_for_memory(min(6 * mb / 1024 + 1, 40.0))     # waits at most six hours, then goes on
    lrat_path = os.path.join(outdir, "lrat_tmp", tag + ".lrat")
    # -U: unit propagation steps only; -i: binary proof; -L: write LRAT; -t: no early time-out
    cmd = [DRAT, cnf_path, proof_path, "-U"] + (["-i"] if binary else []) + ["-L", lrat_path, "-t", "2000000"]
    t2 = time.time()
    chk = subprocess.run(cmd, capture_output=True, text=True).stdout
    t3 = time.time()
    verdict = "VERIFIED" if "s VERIFIED" in chk else "NOT VERIFIED"
    lrat_mb = os.path.getsize(lrat_path) / 1048576 if os.path.exists(lrat_path) else 0
    postponed = False
    if verdict == "VERIFIED":
        with open(os.path.join(outdir, "lrat_tmp", "lock"), "w") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)                # one Lean check at a time
            if wait_for_memory(6 * lrat_mb / 1024 + 1, LEAN_WAIT):
                verdict = GOOD if lean_check(cnf_path, lrat_path) else "NOT VERIFIED (Lean)"
            else:
                postponed = True                            # the main process checks it at the end
    t4 = time.time()
    if os.path.exists(lrat_path) and verdict == GOOD: os.remove(lrat_path)   # kept if the check failed or is postponed
    if slot is not None: slot.close()
    info = (f"solve {t1 - t0:.0f}s, replay {t3 - t2:.0f}s, lean+wait {t4 - t3:.0f}s, "
            f"proof {mb:.0f} MB, lrat {lrat_mb:.0f} MB" + (", Lean check postponed" if postponed else ""))
    return tag, verdict, sha256_of_file(cnf_path), sha256_of_file(proof_path), info


if __name__ == "__main__":
    if len(sys.argv) != 4:
        sys.exit(__doc__)
    try:
        import pysat.solvers  # noqa: F401
    except ImportError:
        sys.exit("verify.py needs the package python-sat (pip install python-sat); see README.md")
    N, W, outdir = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    for tool in (DRAT, LEAN):
        if not os.path.exists(tool):
            sys.exit(f"missing checker: {tool}  (see README.md, 'Setting up')")
    os.makedirs(os.path.join(outdir, "lrat_tmp"), exist_ok=True)
    os.makedirs(os.path.join(outdir, "tmp"), exist_ok=True)
    jobs = [(tag, n, edges, rot, outdir) for tag, n, edges, rot in graphs.instances(N)]
    logname = os.path.join(outdir, f"sweep_{N}_proofs.txt")
    done = set()
    if os.path.exists(logname):
        with open(logname) as f:
            for line in f:
                parts = line.split()
                if len(parts) >= 2 and parts[1] == GOOD: done.add(parts[0])
    todo = [j for j in jobs if j[0] not in done]
    log = open(logname, "a")
    print(f"N={N}: {len(graphs.cases(N))} graphs, {len(jobs)} formulas ({len(done)} already verified, {len(todo)} to do); "
          f"solver {SOLVER}; an answer counts when it is {GOOD}", file=log, flush=True)
    bad, later = 0, []
    with Pool(W, maxtasksperchild=1) as pool:        # one process per formula, see save_certificate
        for tag, verdict, h1, h2, info in pool.imap_unordered(run, todo):
            bad += verdict != GOOD
            print(f"{tag:28s} {verdict:13s} cnf {h1[:16]} proof {h2[:16]}  [{info}]", file=log, flush=True)
            if info.endswith("Lean check postponed"): later.append((tag, h1, h2))
    for tag, h1, h2 in later:                               # nothing else is running now
        lrat_path = os.path.join(outdir, "lrat_tmp", tag + ".lrat")
        t0 = time.time()
        ok = lean_check(os.path.join(outdir, tag + ".cnf"), lrat_path)
        if os.path.exists(lrat_path): os.remove(lrat_path)
        bad -= ok
        verdict = GOOD if ok else "NOT VERIFIED (Lean)"
        print(f"{tag:28s} {verdict:13s} cnf {h1[:16]} proof {h2[:16]}  [postponed Lean check, {time.time() - t0:.0f}s]",
              file=log, flush=True)
    summary = f"N={N}: {len(graphs.cases(N))} graphs, {len(jobs)} formulas, answers without a verified proof: {bad}"
    print(summary, file=log, flush=True)
    print(summary)
    sys.exit(1 if bad else 0)
