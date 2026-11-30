#!/usr/bin/env python3
"""Check stored certificates against the formulas that the Lean program makes.

usage:  python3 lean_check.py CERTDIR WORKERS OUTDIR [N ...]        (default: N = 5 .. 14)

CERTDIR/nN/NAME.cnf and CERTDIR/nN/NAME.drup are the formulas and certificates of a run of
verify.py (or of the recorded run).  For every case with N vertices:

  1. drat-trim checks the certificate against the formula file, admitting only steps that follow
     by unit propagation, and writes it again in the LRAT format;
  2. `formula check N NAME PROOF.lrat` (lean/formula) builds the formula of the case inside the
     Lean program, without reading any formula file, and runs the LRAT checker of Lean's standard
     library on that formula and the proof.

By the theorem `Thrackle.no_pattern_of_lrat` (lean/formula/ThrackleFormula/Theorem.lean), the
verdict VERIFIED of step 2 means: no abstract pattern on the graph of the case, with its rotation
system, satisfies conditions (K) and (T) as they are stated in lean/formula/ThrackleFormula/Spec.lean.
The formula file and drat-trim only serve to produce the LRAT proof; nothing depends on them.

The log OUTDIR/lean_check_N.txt has one line per case and ends with
"N=...: ... formulas, without a verified proof: 0" if all went well.  Cases already logged as
verified are skipped when the run is started again.

Where the programs are (environment):
    DRAT_TRIM   default tools/drat-trim
    FORMULA     default lean/formula/.lake/build/bin/formula
BIG_MB, BIG_SLOTS as in verify.py; LEAN_SLOTS (default 2) Lean checks run at the same time.

Two more settings, for large runs:
    LRAT_DIR    a directory with files NAME.lrat that drat-trim wrote earlier for these certificates.
                Where such a file exists, step 1 is left out and the file is used (and kept).  This
                needs no trust: the LRAT file is only a hint for the checker of step 2.
    ONLY        names of cases, separated by commas; the other cases are left for a later run.
"""
import fcntl, os, subprocess, sys, time
from multiprocessing import Pool
from thrackle import graphs
from thrackle.formula import sha256_of_file

HERE = os.path.dirname(os.path.abspath(__file__))
DRAT = os.environ.get("DRAT_TRIM", os.path.join(HERE, "tools", "drat-trim"))
FORMULA = os.environ.get("FORMULA", os.path.join(HERE, "lean", "formula", ".lake", "build", "bin", "formula"))
BIG_MB = float(os.environ.get("BIG_MB", "300"))
BIG_SLOTS = int(os.environ.get("BIG_SLOTS", "3"))
LEAN_SLOTS = int(os.environ.get("LEAN_SLOTS", "2"))
LRAT_DIR = os.environ.get("LRAT_DIR")
ONLY = set(filter(None, os.environ.get("ONLY", "").split(",")))
GOOD = "VERIFIED(formulaOf)"
ACCEPTED = "s VERIFIED (Std.Tactic.BVDecide.LRAT.check returned true for Thrackle.formulaOf)"


def slot(outdir, name, count):
    """Blocks until one of `count` lock files is free; returns the open, locked file."""
    while True:
        for i in range(count):
            f = open(os.path.join(outdir, "lrat_tmp", f"{name}{i}.lock"), "w")
            try:
                fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
                return f
            except OSError:
                f.close()
        time.sleep(2)


def wait_for_memory(need_gb, limit_s=6 * 3600):
    t0 = time.time()
    while True:
        with open("/proc/meminfo") as f:
            avail = next(int(line.split()[1]) for line in f if line.startswith("MemAvailable")) / 1048576
        if avail >= need_gb or time.time() - t0 >= limit_s: return
        time.sleep(20)


def run(job):
    N, tag, certdir, outdir = job
    cnf = os.path.join(certdir, f"n{N}", tag + ".cnf")
    drup = os.path.join(certdir, f"n{N}", tag + ".drup")
    lrat = os.path.join(outdir, "lrat_tmp", f"n{N}_{tag}.lrat")
    mb = os.path.getsize(drup) / 1048576
    kept = os.path.join(LRAT_DIR, tag + ".lrat") if LRAT_DIR else None
    if kept and os.path.exists(kept):               # an LRAT file from an earlier run of drat-trim
        lrat, out = kept, "s VERIFIED"
        t0 = t1 = time.time()
    else:
        kept = None
        with open(drup, "rb") as f:
            binary = b"\0" in f.read(4096)          # a text proof contains no NUL byte
        big = slot(outdir, "big", BIG_SLOTS) if mb > BIG_MB else None
        if big is not None: wait_for_memory(min(6 * mb / 1024 + 1, 40.0))
        t0 = time.time()
        out = subprocess.run([DRAT, cnf, drup, "-U"] + (["-i"] if binary else []) + ["-L", lrat, "-t", "2000000"],
                             capture_output=True, text=True).stdout
        t1 = time.time()
        if big is not None: big.close()
    verdict = "NOT VERIFIED (drat-trim)"
    lrat_mb = os.path.getsize(lrat) / 1048576 if os.path.exists(lrat) else 0
    if "s VERIFIED" in out:
        lean = slot(outdir, "lean", LEAN_SLOTS)
        wait_for_memory(6 * lrat_mb / 1024 + 3)
        out = subprocess.run([FORMULA, "check", str(N), tag, lrat], capture_output=True, text=True).stdout
        lean.close()
        verdict = GOOD if ACCEPTED in out else "NOT VERIFIED (Lean)"
    t2 = time.time()
    if kept is None and os.path.exists(lrat): os.remove(lrat)
    return tag, verdict, sha256_of_file(cnf)[:16], sha256_of_file(drup)[:16], \
        (f"replay {t1 - t0:.0f}s" if kept is None else "LRAT file of an earlier replay") + \
        f", lean+wait {t2 - t1:.0f}s, proof {mb:.0f} MB, lrat {lrat_mb:.0f} MB"


if __name__ == "__main__":
    if len(sys.argv) < 4: sys.exit(__doc__)
    certdir, workers, outdir = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    sizes = [int(a) for a in sys.argv[4:]] or list(range(5, 15))
    os.makedirs(os.path.join(outdir, "lrat_tmp"), exist_ok=True)
    for N in sizes:
        path = os.path.join(outdir, f"lean_check_{N}.txt")
        done = set()
        if os.path.exists(path):
            with open(path) as f:
                done = {line.split()[0] for line in f if f" {GOOD} " in line}
        tags = [tag for tag, n, edges, rot in graphs.instances(N)]
        jobs = [(N, tag, certdir, outdir) for tag in tags if tag not in done and (not ONLY or tag in ONLY)]
        left = len(tags) - len(done) - len(jobs)
        with open(path, "a") as log:
            print(f"N={N}: {len(tags)} formulas ({len(done)} already verified, {len(jobs)} to do"
                  + (f", {left} left for a later run" if left else "") + "); the formula is made by "
                  f"the Lean program, the proof comes from the stored certificate; an answer counts when it is {GOOD}",
                  file=log, flush=True)
            bad = 0
            with Pool(workers, maxtasksperchild=1) as pool:
                for tag, verdict, h1, h2, info in pool.imap_unordered(run, jobs):
                    bad += verdict != GOOD
                    print(f"{tag:28s} {verdict:20s} cnf {h1} proof {h2}  [{info}]", file=log, flush=True)
            print(f"N={N}: {len(tags)} formulas, without a verified proof: {bad + left}"
                  + (f" ({left} of them not yet examined)" if left else ""), file=log, flush=True)
