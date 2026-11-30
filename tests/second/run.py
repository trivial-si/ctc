#!/usr/bin/env python3
"""Test 3 of Section 3.3: a second program for the formulas.

enc2.py and graphs2.py were written by a second, independent run of the AI system from a text
description of the conditions alone, without access to thrackle/conditions.py.  They are kept
exactly as their author left them (their SHA-256 digests are in the first lines of the logs).
enc2.py encodes more than conditions (T) and (K); this script removes the surplus with three
one-line changes that the same author provided (below), so that what is left is: the orders are
linear, condition (K), and condition (T).  Each change removes clauses or frees a variable.

The second program differs from the first in its translation into clauses, and in its list of
cases: every rotation system up to mirror image, without the use of automorphisms (three for a
figure-eight, two for a dumbbell and for a theta graph).

usage:  python3 tests/second/run.py N --digests [WORKERS]  compare the formulas with the recorded run
        python3 tests/second/run.py N WORKERS OUTDIR       solve and check, as verify.py does
        python3 tests/second/count2.py                      the comparison on eleven test graphs
Recorded run: data/second/second_13_minimal_proofs.txt (64 formulas), second_14_minimal_proofs.txt (78),
data/second/eleven_graphs.txt.  The recorded logs give the first 16 hexadecimal digits of the
SHA-256 digests, so that is what --digests compares.  They also list a file mutations2.py: the
function `patched_class` below was copied from it, the rest of it is not needed here.  ENCODING.md
is the text from which enc2.py was written.  In the names of this program a figure-eight is
called "eight" (in the first program "wedge").
"""
import fcntl, hashlib, inspect, os, re, subprocess, sys, tempfile, textwrap, time
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, HERE); sys.path.insert(0, ROOT)
import enc2, graphs2            # noqa: E402
import verify                   # noqa: E402   (save_certificate, lean_check, the paths of the checkers)

# the three changes: no triangles other than (u; e1, e2; r); no equal colours beyond the corners of
# a triangle; a free colour at the start of every other edge at u
T = ("cond_C", "sig = self.triangle((g, r, h), {x: (g, r), y: (r, h)}, eqs, onside)", "sig = {}")
Q = ("triangle", "b.imp_eq(cond, col[v], col[w])", "pass")
F = ("triangle", "start[(e, z)] = sg if e in sweep else -sg", "start[(e, z)] = b.new()")


def patched_class(patches, name):
    """patches: list of (method name, old text, new text); old must occur exactly once"""
    by_method = {}
    for meth, old, new in patches:
        by_method.setdefault(meth, []).append((old, new))
    attrs = {}
    for meth, subs in by_method.items():
        src = textwrap.dedent(inspect.getsource(getattr(enc2.Encoding, meth)))
        for old, new in subs:
            assert src.count(old) == 1, (meth, old, src.count(old))
            if "\n" in new:
                line = next(l for l in src.split("\n") if old in l)
                indent = re.match(r" *", line).group(0)
                new = new.replace("\n", "\n" + indent)
            src = src.replace(old, new)
        ns = {}
        exec(compile(src, "<patched %s>" % meth, "exec"), vars(enc2), ns)
        attrs[meth] = ns[meth]
    return type(name, (enc2.Encoding,), attrs)


def jobs(N):
    for kind, params in graphs2.family(N):
        n, edges = graphs2.build(kind, params)
        for ri, rot in enumerate(graphs2.rotation_systems_up_to_mirror(n, edges)):
            yield f"{kind}_{'_'.join(map(str, params))}_rot{ri}", n, edges, rot


def text_of(n, edges, rot):
    enc = patched_class([T, Q, F], "Minimal")(n, edges, rot)
    return enc, f"p cnf {enc.nv} {len(enc.clauses)}\n" + "".join(" ".join(map(str, c)) + " 0\n" for c in enc.clauses)


def digest_job(job):
    tag, n, edges, rot = job
    return tag, hashlib.sha256(text_of(n, edges, rot)[1].encode()).hexdigest()


def run(job):
    tag, n, edges, rot, outdir = job
    from pysat.solvers import Solver
    tempfile.tempdir = os.path.abspath(os.path.join(outdir, "tmp"))
    t0 = time.time()
    enc, text = text_of(n, edges, rot)
    cnf_path = os.path.join(outdir, tag + ".cnf")
    with open(cnf_path, "w") as f: f.write(text)
    s = Solver(name=verify.SOLVER, bootstrap_with=enc.clauses, with_proof=True)
    enc.clauses = None; enc.b.clauses = None
    answer = s.solve()
    t1 = time.time()
    if answer:
        s.delete()
        return tag, "SAT", "", "", t1 - t0, t1 - t0
    proof_path = os.path.join(outdir, tag + ".drup")
    binary = verify.save_certificate(s, proof_path)
    s.delete()
    lrat_path = os.path.join(outdir, "lrat_tmp", tag + ".lrat")
    cmd = [verify.DRAT, cnf_path, proof_path, "-U"] + (["-i"] if binary else []) + ["-L", lrat_path, "-t", "2000000"]
    chk = subprocess.run(cmd, capture_output=True, text=True).stdout
    verdict = "VERIFIED" if "s VERIFIED" in chk else "NOT VERIFIED"
    if verdict == "VERIFIED":
        with open(os.path.join(outdir, "lrat_tmp", "lock"), "w") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)        # one Lean check at a time, to bound memory
            verdict = "VERIFIED+LEAN" if verify.lean_check(cnf_path, lrat_path) else "NOT VERIFIED (Lean)"
    if os.path.exists(lrat_path): os.remove(lrat_path)
    return tag, verdict, verify.sha256_of_file(cnf_path), verify.sha256_of_file(proof_path), t1 - t0, time.time() - t0


if __name__ == "__main__":
    if len(sys.argv) < 3: sys.exit(__doc__)
    N = int(sys.argv[1])
    logname = f"second_{N}_minimal_proofs.txt"
    if sys.argv[2] == "--digests":
        recorded = {}
        with open(os.path.join(ROOT, "data", "second", logname)) as f:
            for line in f:
                m = re.match(r"(\S+)\s+VERIFIED\+LEAN cnf (\w+) ", line)
                if m: recorded[m.group(1)] = m.group(2)
        same = different = 0
        with Pool(int(sys.argv[3]) if len(sys.argv) > 3 else 1) as pool:
            for tag, digest in pool.imap(digest_job, list(jobs(N))):
                ok = digest.startswith(recorded.get(tag, "?"))
                same += ok; different += not ok
                print(f"{tag:28s} sha256 {digest[:16]}  {'same as recorded' if ok else 'DIFFERENT'}", flush=True)
        print(f"N={N}: {same + different} formulas, {same} identical to the recorded run, {different} different")
        sys.exit(1 if different else 0)
    W, outdir = int(sys.argv[2]), sys.argv[3]
    os.makedirs(os.path.join(outdir, "lrat_tmp"), exist_ok=True)
    os.makedirs(os.path.join(outdir, "tmp"), exist_ok=True)
    todo = [j + (outdir,) for j in jobs(N)]
    done = set()
    path = os.path.join(outdir, logname)
    if os.path.exists(path):
        with open(path) as f:
            done = {line.split()[0] for line in f if len(line.split()) >= 2 and line.split()[1] == "VERIFIED+LEAN"}
    log = open(path, "a")
    print(f"N={N}: {len(todo)} formulas ({len(done)} already verified); second program, conditions reduced to (T) and (K); "
          f"solver {verify.SOLVER}; an answer counts when it is VERIFIED+LEAN", file=log, flush=True)
    for name in ("enc2.py", "graphs2.py"):
        print(f"sha256 {verify.sha256_of_file(os.path.join(HERE, name))}  tests/second/{name}", file=log, flush=True)
    bad = 0
    with Pool(W, maxtasksperchild=1) as pool:        # one process per formula, see verify.save_certificate
        for tag, verdict, h1, h2, ts, tt in pool.imap_unordered(run, [j for j in todo if j[0] not in done]):
            bad += verdict != "VERIFIED+LEAN"
            print(f"{tag:28s} {verdict:13s} cnf {h1[:16]} proof {h2[:16]}  [solve {ts:.0f}s, all {tt:.0f}s]", file=log, flush=True)
    summary = f"N={N}: {len(todo)} formulas, answers without a verified proof: {bad}"
    print(summary, file=log, flush=True); print(summary)
    sys.exit(1 if bad else 0)
