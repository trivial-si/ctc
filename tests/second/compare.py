#!/usr/bin/env python3
"""Test 3 of Section 3.3, the comparison on eleven test graphs: the second program reduced to
conditions (T) and (K) (as in run.py) against the first program (thrackle/).

For every rotation system of each graph, both programs must give the same number of abstract
patterns, that is, of assignments of the sign and order unknowns that extend to a solution of the
formula.  (count2.py makes the corresponding comparison for the second program as it was written,
with its fuller set of conditions; the last column repeats those numbers.)

usage:  python3 tests/second/compare.py          seconds; needs the package python-sat
Recorded output: data/second/eleven_graphs_TK.txt
"""
import os, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.dirname(HERE))
import graphs2, count2, run                       # noqa: E402   the second program
from common import solutions                      # noqa: E402   the first program

Minimal = run.patched_class([run.T, run.Q, run.F], "Minimal")
ok = True
for name, (n, edges), full in count2.VALIDATION:
    t0 = time.time()
    second, first = [], []
    for rot in graphs2.all_rotation_systems(n, edges):
        second.append(count2.count_projected(Minimal(n, edges, rot)))
        first.append(len(solutions(n, list(edges), rot)))
    same = second == first
    ok = ok and same
    print("%-44s second program %4d %-17s first program %4d %-17s %s  (fuller conditions: %d)  (%.1fs)" % (
        name, sum(second), second, sum(first), first, "SAME" if same else "DIFFERENT", full, time.time() - t0), flush=True)
print("ALL SAME" if ok else "SOME DIFFERENT")
sys.exit(0 if ok else 1)
