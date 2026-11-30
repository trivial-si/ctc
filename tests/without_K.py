#!/usr/bin/env python3
"""Remark 3.5 of the paper: condition (T) alone, without condition (K).

For every case with N vertices a formula is made of the statements "the orders are linear" and of
condition (T) only, and the solver is asked whether it has a solution.  No certificates are
written, so these answers rest on the solver.

usage:  python3 tests/without_K.py [N ...]      default 5 6 7 (seconds); 8 takes some minutes
Needs the package python-sat.  Recorded output: data/without_K.txt
"""
import sys, time
import common                                       # noqa: F401   (puts the repository on the path)
from thrackle import graphs, boolexpr
from thrackle.conditions import orders_and_cuts, triangles


def without_K(n, edges, rot):
    from pysat.solvers import Solver
    boolexpr.reset()
    labels = []
    S, O, cons = orders_and_cuts(n, edges, rot, labels=labels)
    tri = triangles(n, edges, rot, S, O)
    cnf = boolexpr.CNF()
    for label, c in zip(labels, cons):
        if label[0] == "order": cnf.assert_true(c)  # the statements of (K) are left out
    for c in tri: cnf.assert_true(c)
    with Solver(name="cadical195", bootstrap_with=cnf.clauses) as s:
        return s.solve(), len(cnf.clauses)


if __name__ == "__main__":
    for N in [int(a) for a in sys.argv[1:]] or [5, 6, 7]:
        t0 = time.time()
        yes = no = 0
        for tag, n, edges, rot in graphs.instances(N):
            t1 = time.time()
            sat, clauses = without_K(n, edges, rot)
            yes += sat; no += not sat
            print(f"n{N}/{tag:26s} {clauses:7d} clauses  {'HAS A SOLUTION' if sat else 'no solution'}  [{time.time() - t1:.0f}s]", flush=True)
        print(f"N={N}: {yes + no} formulas with (T) alone: {no} without a solution, {yes} with a solution  [{time.time() - t0:.0f}s]", flush=True)
