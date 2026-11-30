#!/usr/bin/env python3
"""Test 1 of Section 3.3: graphs that have thrackles.

For each of 27 thrackleable graphs: the number of thrackles (enumeration program tests/engine,
which builds drawings edge by edge and uses none of the conditions), against the number of abstract
patterns that satisfy conditions (T) and (K), that is, the number of solutions of the formulas,
summed over all rotation systems.  The second number must be at least the first: every thrackle
gives a solution.  It is larger for the graphs for which (T) and (K) are not sufficient.

usage:  python3 tests/count_patterns.py [first] [last]        (indices 0 .. 26; about 40 minutes for all)
"""
import sys, time
from common import TEST_GRAPHS, rotation_systems, solutions, thrackle_count, vertices

if __name__ == "__main__":
    lo = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    hi = int(sys.argv[2]) if len(sys.argv) > 2 else len(TEST_GRAPHS) - 1
    equal = more = fewer = 0
    for idx in range(lo, hi + 1):
        name, edges = TEST_GRAPHS[idx]
        n = vertices(edges)
        t0 = time.time()
        want = thrackle_count(edges)
        rots = list(rotation_systems(n, edges))
        got = sum(len(solutions(n, edges, rot)) for rot in rots)
        equal += got == want; more += got > want; fewer += got < want
        print(f"[{idx:2d}] {name:58s} n={n:2d} m={len(edges):2d} rotation systems {len(rots):3d}: thrackles {want:7d}  "
              f"patterns with (T),(K) {got:7d}  {'EQUAL' if got == want else 'MORE' if got > want else 'FEWER (ERROR)'}  "
              f"[{time.time() - t0:.0f}s]", flush=True)
    print(f"graphs {hi - lo + 1}: equal {equal}, more patterns than thrackles {more}, fewer {fewer}", flush=True)
    sys.exit(1 if fewer else 0)
