#!/usr/bin/env python3
"""Put the logs of verify_stream.py from several machines together.

usage:  python3 stream_summary.py N LOG [LOG ...]

Every LOG is a file stream_N.txt.  The program checks that every case with N vertices has a line
with the verdict VERIFIED(steps) in at least one log, that the logs agree on the digest of every
formula (and with data/nN/SHA256SUMS, if that file exists), and, for a case that was done more than
once with the same solver, that the proofs have the same digest (the solver is deterministic).
Last line: "N=...: ... formulas, without a verified proof: 0" if all is well.
"""
import os, sys
from thrackle import graphs

HERE = os.path.dirname(os.path.abspath(__file__))
if len(sys.argv) < 3: sys.exit(__doc__)
N = int(sys.argv[1])
tags = [tag for tag, n, edges, rot in graphs.instances(N)]
recorded = {}
sums = os.path.join(HERE, "data", f"n{N}", "SHA256SUMS")
if os.path.exists(sums):
    with open(sums) as f:
        for line in f:
            digest, name = line.split()
            recorded[os.path.basename(name)] = digest
seen, problems, notes = {}, [], []
for path in sys.argv[2:]:
    solver = "?"
    with open(path) as f:
        for line in f:
            w = line.split()
            if line.startswith("N=") and "solver CaDiCaL" in line:
                solver = line.split("solver CaDiCaL ")[1].split(" writing")[0]
            if len(w) > 5 and w[1] == "VERIFIED(steps)":
                seen.setdefault(w[0], []).append((path, solver, w[w.index("cnf") + 1], w[w.index("proof") + 1]))
            elif len(w) > 1 and w[0] in tags and "verified elsewhere" not in line:
                # a case that got no verified proof in this log: shown; it counts if no log has one
                notes.append(f"{path}: {line.strip()[:120]}")
                if "SATISFIABLE" in line: problems.append(f"{w[0]}: a solver reported a solution, see {path}")
missing = [t for t in tags if t not in seen]
twice = 0
for tag, lines in seen.items():
    if tag not in tags: problems.append(f"{tag}: not a case with {N} vertices")
    cnfs = {c for _, _, c, _ in lines}
    if len(cnfs) > 1: problems.append(f"{tag}: the logs give different digests of the formula: {sorted(cnfs)}")
    rec = recorded.get(tag + ".cnf")
    if rec and not all(rec.startswith(c) for c in cnfs): problems.append(f"{tag}: formula digest differs from data/n{N}/SHA256SUMS")
    by_solver = {}
    for _, solver, _, proof in lines: by_solver.setdefault(solver, set()).add(proof)
    if len(lines) > 1: twice += 1
    for solver, proofs in by_solver.items():
        if len(proofs) > 1: problems.append(f"{tag}: two runs of CaDiCaL {solver} gave different proofs: {sorted(proofs)}")
for path in sys.argv[2:]:
    print(f"{path}: {sum(1 for ls in seen.values() for l in ls if l[0] == path)} verified cases")
print(f"cases verified more than once: {twice}" + ("" if not twice else " (their digests are compared above)"))
for x in notes: print("NOTE", x)
for p in problems: print("PROBLEM", p)
for t in missing: print("MISSING", t)
print(f"N={N}: {len(tags)} formulas, without a verified proof: {len(missing)}" + (f"; problems: {len(problems)}" if problems else ""))
sys.exit(1 if missing or problems else 0)
