#!/usr/bin/env python3
"""
count2.py -- projected model counter and the validation table.

count(n, edges, rot) = number of solutions of the formula projected onto the data variables
(sign and order variables), by enumeration with blocking clauses on the data variables only.
"""
import random
import sys
import time

from pysat.solvers import Solver

import enc2
import graphs2

SOLVER = "cadical195"


def count_projected(enc, limit=None, collect=None):
    s = Solver(name=SOLVER, bootstrap_with=enc.clauses)
    data = enc.data
    cnt = 0
    try:
        while s.solve():
            model = s.get_model()
            val = {abs(l): l for l in model}
            cnt += 1
            if collect is not None:
                collect.append(model)
            if not data:
                break
            s.add_clause([-val[v] for v in data])
            if limit is not None and cnt >= limit:
                break
    finally:
        s.delete()
    return cnt


def count_graph(n, edges, parts="ABC", link=False, collect=None):
    """sum over ALL rotation systems; returns (total, list of per-rotation counts)"""
    per = []
    for rot in graphs2.all_rotation_systems(n, edges):
        enc = enc2.encode(n, edges, rot, parts=parts, link=link)
        models = [] if collect is not None else None
        c = count_projected(enc, collect=models)
        if collect is not None:
            collect.append((rot, enc, models))
        per.append(c)
    return sum(per), per


def scramble(n, edges, rng):
    """random relabelling of vertices, random order of edges, random directions"""
    perm = list(range(n))
    rng.shuffle(perm)
    es = [(perm[t], perm[h]) for t, h in edges]
    rng.shuffle(es)
    es = [(h, t) if rng.random() < 0.5 else (t, h) for t, h in es]
    return n, es


VALIDATION = [
    ("C4", graphs2.cycle(4), 0),
    ("C5", graphs2.cycle(5), 2),
    ("C6", graphs2.cycle(6), 16),
    ("C7", graphs2.cycle(7), 184),
    ("C3 + tail of 2", graphs2.cycle_with_tails(3, [(0, 2)]), 4),
    ("C3 + tail of 3", graphs2.cycle_with_tails(3, [(0, 3)]), 20),
    ("C5 + tail of 1", graphs2.cycle_with_tails(5, [(0, 1)]), 16),
    ("C5 + pendants at 0,1", graphs2.cycle_with_tails(5, [(0, 1), (1, 1)]), 202),
    ("C5 + pendants at 0,2", graphs2.cycle_with_tails(5, [(0, 1), (2, 1)]), 158),
    ("C3 + pendants at 0,1", graphs2.cycle_with_tails(3, [(0, 1), (1, 1)]), 6),
    ("double star (edge + 2 pendants at each end)", graphs2.double_star(), 72),
]

if __name__ == "__main__":
    nscr = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    rng = random.Random(20261126)
    ok = True
    for name, (n, edges), expected in VALIDATION:
        t0 = time.time()
        total, per = count_graph(n, edges)
        line = "%-45s expected %4d  obtained %4d  per rotation %s  %s  (%.1fs)" % (
            name, expected, total, per, "OK" if total == expected else "MISMATCH", time.time() - t0)
        print(line, flush=True)
        ok = ok and total == expected
        for i in range(nscr):
            n2, e2 = scramble(n, edges, rng)
            t2, per2 = count_graph(n2, e2)
            if t2 != total:
                ok = False
            print("     scrambled copy %d: %d %s %s" % (i, t2, per2, "same" if t2 == total else "DIFFERENT"),
                  flush=True)
    print("ALL OK" if ok else "SOME MISMATCH")
