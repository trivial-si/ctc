#!/usr/bin/env python3
"""Write the formulas again and compare them with the ones that were solved.

usage:  python3 formulas.py [-j WORKERS] [-o OUTDIR] [N ...]        (default: N = 5 .. 14)

For every figure-eight, dumbbell and theta graph without a 4-cycle on N vertices and each of its
two rotation systems, the formula is generated and its SHA-256 digest is compared with the digest
of the formula of the certified run (data/SHA256SUMS; for N = 15 and 16, data/nN/SHA256SUMS).  With -o the
formulas are also written to OUTDIR/nN/TAG.cnf.  Needs Python 3 only.  Time: seconds up to 11
vertices, about 15 minutes of processor time for all 296 formulas, and as much again for the 88
formulas with 15 vertices.
"""
import hashlib, os, sys
from multiprocessing import Pool
from thrackle import graphs
from thrackle.formula import formula, dimacs

HERE = os.path.dirname(os.path.abspath(__file__))


def recorded():
    """the digests of the certified run (5 to 14 vertices) and of the formulas for 15 and 16 vertices"""
    out = {}
    for path in (os.path.join(HERE, "data", "SHA256SUMS"), os.path.join(HERE, "data", "n15", "SHA256SUMS"),
                 os.path.join(HERE, "data", "n16", "SHA256SUMS")):
        if not os.path.exists(path): continue
        with open(path) as f:
            for line in f:
                digest, name = line.split()
                out[name] = digest
    return out


def one(job):
    N, tag, n, edges, rot, outdir = job
    cnf, _, _ = formula(n, edges, rot)
    text = dimacs(cnf).encode()
    if outdir:
        os.makedirs(os.path.join(outdir, f"n{N}"), exist_ok=True)
        with open(os.path.join(outdir, f"n{N}", tag + ".cnf"), "wb") as f:
            f.write(text)
    return N, tag, cnf.nv, len(cnf.clauses), hashlib.sha256(text).hexdigest()


if __name__ == "__main__":
    args = sys.argv[1:]
    workers, outdir = 1, None
    while args and args[0] in ("-j", "-o"):
        if args[0] == "-j": workers = int(args[1])
        else: outdir = args[1]
        args = args[2:]
    sizes = [int(a) for a in args] or list(range(5, 15))
    want = recorded()
    jobs = [(N, tag, n, edges, rot, outdir) for N in sizes for tag, n, edges, rot in graphs.instances(N)]
    same = different = unknown = 0
    with Pool(workers) as pool:
        for N, tag, nv, nc, digest in pool.imap(one, jobs):
            ref = want.get(f"n{N}/{tag}.cnf")
            verdict = "no recorded digest" if ref is None else "same as certified" if ref == digest else "DIFFERENT"
            same += verdict == "same as certified"; different += verdict == "DIFFERENT"; unknown += ref is None
            print(f"n{N}/{tag:26s} {nv:7d} variables {nc:7d} clauses  sha256 {digest[:16]}  {verdict}", flush=True)
    print(f"{len(jobs)} formulas: {same} identical to the certified ones, {different} different, {unknown} without a recorded digest")
    sys.exit(1 if different else 0)
