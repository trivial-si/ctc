#!/usr/bin/env python3
"""Test 4 of Section 3.3: do conditions (T) and (K), as printed in the paper, say what the formulas say?

`printed_T` and `printed_K` below implement the two conditions directly from the text of
Section 2 of the paper: no solver, and no code shared with thrackle/conditions.py.  They are
compared with the formulas in two ways.

  exhaustive  for a small graph every abstract pattern is tested; the patterns accepted by the
              printed conditions must be exactly the solutions of the formula.
  random      for a larger graph that has thrackles, solutions of the formula are changed in a few
              random places (a sign, or two neighbours in an order); for each changed pattern the
              verdict of the printed conditions must equal the solver's verdict on the formula with
              that pattern fixed.

An abstract pattern: sign[(e, f)] = sgn(e, f) for independent e < f (and sgn(f, e) = -sgn(e, f)),
orders[e] = the edges that cross e in the order in which e, run through in its direction, meets
them, rot[v] = counterclockwise list of the edges at a vertex v of degree above 2.

usage:  python3 tests/literal_check.py [quick|big]
    (no argument)  every pattern of six small graphs (one of them the smallest figure-eight) and the
                   random comparison: 3 minutes
    quick          smaller version, half a minute
    big            every pattern of the smallest dumbbell and of the smallest theta graph without a
                   4-cycle (3,057,647,616 patterns for each rotation system): 4 minutes
Needs the package python-sat.  Recorded output: data/literal_check.txt, data/literal_check_big.txt.
"""
import itertools, random, sys, time
from common import formula_vars, literals, solutions, cycle as cycle_edges
from thrackle import graphs


# ----------------------------------------------------------------------------------------------
# The printed conditions
# ----------------------------------------------------------------------------------------------
class Pattern:
    def __init__(self, n, edges, rot, sign, orders):
        self.n, self.edges, self.rot, self.sign, self.orders = n, edges, rot, sign, orders
        self.m = len(edges)
        self.pos = [{f: i for i, f in enumerate(o)} for o in orders]
        self.at = {v: [e for e in range(self.m) if v in edges[e]] for v in range(n)}

    def indep(self, e, f):
        return e != f and not (set(self.edges[e]) & set(self.edges[f]))

    def sgn(self, e, f):            # +1: e crosses f from the left of f to its right
        return self.sign[(e, f)] if e < f else -self.sign[(f, e)]

    def other(self, e, v):
        a, b = self.edges[e]
        return b if a == v else a

    def ccw(self, v):               # counterclockwise order of the edges at v
        return self.rot[v] if v in self.rot else self.at[v]


def printed_T(P):
    """(T) for every pair of edges e1, e2 with a common end u and every edge r crossing both."""
    return all(triangle_ok(P, u, e1, e2, r) for u, e1, e2, r in triangles_of(P))


def triangles_of(P):
    for u in range(P.n):
        for e1, e2 in itertools.combinations(P.at[u], 2):
            for r in range(P.m):
                if P.indep(r, e1) and P.indep(r, e2):
                    yield u, e1, e2, r


def triangle_ok(P, u, e1, e2, r):
    gamma = (e1, e2, r)

    def meets_on_gamma(e, s):
        """the crossing of e with the edge s of the triangle lies on the closed curve"""
        if s == r:                                  # between e1 and e2 in the order of r
            lo, hi = sorted((P.pos[r][e1], P.pos[r][e2]))
            return lo < P.pos[r][e] < hi
        if P.edges[s][0] == u:                      # between u and r along s
            return P.pos[s][e] < P.pos[s][r]
        return P.pos[s][e] > P.pos[s][r]

    # two colours such that along every other edge the colour changes exactly at the crossings with
    # the curve: a system of equations colour(p) + colour(q) = parity; union-find with parities
    parent, par = {}, {}

    def find(p):                                    # root of p, and colour(p) + colour(root)
        if p not in parent:
            parent[p], par[p] = p, 0
        d = 0
        while parent[p] != p:
            d ^= par[p]; p = parent[p]
        return p, d

    def join(p, q, d):                              # colour(p) + colour(q) = d
        rp, dp = find(p); rq, dq = find(q)
        if rp == rq:
            return (dp ^ dq) == d
        parent[rp], par[rp] = rq, dp ^ dq ^ d
        return True

    for e in range(P.m):
        if e in gamma: continue
        tail, head = P.edges[e]
        last = ("v", tail) if tail != u else None   # the vertex u lies on the curve: not coloured
        d = 0
        for f in P.orders[e]:
            if f in gamma:
                if meets_on_gamma(e, f): d ^= 1
                continue
            p = ("x", min(e, f), max(e, f))
            if last is not None and not join(last, p, d): return False
            last, d = p, 0
        if head != u:
            if last is not None and not join(last, ("v", head), d): return False
    return True


def printed_K(P):
    """(K) for every edge r."""
    return all(cut_ok(P, r) for r in range(P.m))


def cut_ok(P, r):
    return all(ok for _, ok in cut_parts(P, r))


def cut_parts(P, r, triples=False):
    """(K) for the edge r, one statement after the other, each with its verdict:
        ("K1", r, z, the edges with a leg at z in the order of rot(z))    for a vertex z with at least three legs
        ("K2", r, z, e1, e2, w, f1, f2)                                   for two paths
    With triples=True (tests/constraint_check.py) a vertex with more than three legs is followed by
    (K1) in the printed form, ("K1", r, z, a, b, c) for every three of its edges, decided in the same way."""
    x, y = P.edges[r]
    crossing = P.orders[r]                          # the edges that cross r, from x to y

    def clockwise_after(v):                         # the edges at v other than r, clockwise from r
        lst = P.ccw(v); i = lst.index(r)
        return (lst[i + 1:] + lst[:i])[::-1]

    # arrival points of the legs on the boundary of the disc, in the direction of traversal:
    # left side of r from x to y, arc around y, right side from y to x, arc around x.
    # A leg is (edge, the end of the edge it starts from).
    boundary = []
    for e in crossing:                              # e comes from the left of r iff sgn(e, r) = +1
        tail, head = P.edges[e]
        boundary.append((e, tail) if P.sgn(e, r) == 1 else (e, head))
    for e in clockwise_after(y):
        boundary.append((e, P.other(e, y)))
    for e in reversed(crossing):
        tail, head = P.edges[e]
        boundary.append((e, head) if P.sgn(e, r) == 1 else (e, tail))
    for e in clockwise_after(x):
        boundary.append((e, P.other(e, x)))
    where = {leg: i for i, leg in enumerate(boundary)}
    L = len(boundary)
    assert len(where) == L

    legs_at = {}
    for (e, z) in boundary:
        legs_at.setdefault(z, []).append(e)
    assert x not in legs_at and y not in legs_at

    # (K1) the legs at z arrive in the cyclic order in which their edges leave z
    for z, es in legs_at.items():
        if len(es) >= 3:
            at_z = [e for e in P.ccw(z) if e in es]
            for part in [at_z] + (list(itertools.combinations(at_z, 3)) if triples and len(at_z) > 3 else []):
                seq = [where[(e, z)] for e in part]
                yield ("K1", r, z) + tuple(part), sum(seq[i] > seq[(i + 1) % len(seq)] for i in range(len(seq))) == 1

    def on_leg(e, z, f):
        """the crossing of e with f lies on the leg of e at z"""
        if not P.indep(e, r): return True           # e ends at x or y: the whole edge is the leg
        before_r = P.pos[e][f] < P.pos[e][r]
        return before_r if P.edges[e][0] == z else not before_r

    # (K2) two paths A (at z, from P1 to P2) and B (at another vertex w, from Q1 to Q2)
    paths = [(z, e1, e2) for z, es in legs_at.items() for e1, e2 in itertools.combinations(es, 2)]
    for (z, e1, e2), (w, f1, f2) in itertools.combinations(paths, 2):
        if z == w: continue
        P1, P2, Q1, Q2 = where[(e1, z)], where[(e2, z)], where[(f1, w)], where[(f2, w)]
        inside = lambda Q: 0 < (Q - P1) % L < (P2 - P1) % L      # Q in the part from P1 to P2
        # A runs along e1 towards z and along e2 away from z: +1 where that is the edge's direction
        dir_a = ((e1, 1 if P.edges[e1][1] == z else -1), (e2, 1 if P.edges[e2][0] == z else -1))
        dir_b = ((f1, 1 if P.edges[f1][1] == w else -1), (f2, 1 if P.edges[f2][0] == w else -1))
        total = 0
        for e, de in dir_a:
            for f, df in dir_b:
                if P.indep(e, f) and on_leg(e, z, f) and on_leg(f, w, e):
                    total += de * df * P.sgn(e, f)
        yield ("K2", r, z, e1, e2, w, f1, f2), total == int(inside(Q1)) - int(inside(Q2))


def printed(P):
    return printed_T(P) and printed_K(P)


# ----------------------------------------------------------------------------------------------
# Graphs
# ----------------------------------------------------------------------------------------------
def cycle(p):
    return p, cycle_edges(p), [{}]


def tadpole(p, k):
    """the cycle of length p with a path of k edges at vertex 0; both rotations at that vertex"""
    edges = [(i, (i + 1) % p) for i in range(p)]
    prev = 0
    for j in range(k):
        edges.append((prev, p + j)); prev = p + j
    return p + k, edges, [{0: [0, p - 1, p]}, {0: [0, p, p - 1]}]


def cycle_with_paths(p, a, b):
    """the cycle of length p with paths of a and b edges at vertex 0 (the second one directed
    towards that vertex); three of the rotations at vertex 0"""
    edges = [(i, (i + 1) % p) for i in range(p)]
    nxt, first, prev = p, p, 0
    for _ in range(a):
        edges.append((prev, nxt)); prev = nxt; nxt += 1
    pts = list(range(nxt, nxt + b)) + [0]
    for i in range(b):
        edges.append((pts[i], pts[i + 1]))
    last = len(edges) - 1
    a0, a1 = 0, p - 1
    return nxt + b, edges, [{0: [a0, a1, first, last]}, {0: [a0, a1, last, first]}, {0: [a0, first, a1, last]}]


def two_triangles():
    """the smallest figure-eight, with a third rotation system besides the two of graphs.py"""
    n, edges, rots = graphs.figure_eight(3, 3)
    return n, edges, rots + [{0: [0, 2, 5, 3]}]


def small_graphs():
    yield "5-cycle", cycle(5)
    yield "two triangles with a common vertex", two_triangles()
    yield "triangle with a path of 2 edges", tadpole(3, 2)
    yield "triangle with a path of 3 edges", tadpole(3, 3)
    yield "two triangles joined by an edge", graphs.dumbbell(3, 3, 1)
    yield "theta graph with paths of 1, 2, 4 edges", graphs.theta(1, 2, 4)
    yield "5-cycle with a pendant edge", tadpole(5, 1)
    yield "6-cycle", cycle(6)


def larger_graphs():
    yield "7-cycle", cycle(7)
    yield "8-cycle", cycle(8)
    yield "6-cycle with a path of 2 edges", tadpole(6, 2)
    yield "5-cycle with a path of 3 edges", tadpole(5, 3)
    yield "7-cycle with a pendant edge", tadpole(7, 1)
    yield "5-cycle with paths of 3 and 1 edges at one vertex", cycle_with_paths(5, 3, 1)
    # one edge deleted from a dumbbell and from a theta graph, away from the two vertices of degree 3
    n, edges, rots = graphs.dumbbell(5, 6, 1)
    yield "5-cycle and 6-cycle joined by an edge, one edge of the 6-cycle deleted", delete_edge(n, edges, rots, len(edges) - 3)
    n, edges, rots = graphs.theta(2, 3, 4)
    yield "theta graph with paths of 2, 3, 4 edges, one edge of the longest path deleted", delete_edge(n, edges, rots, len(edges) - 2)


def delete_edge(n, edges, rots, k):
    shift = lambda e: e - (e > k)
    return n, edges[:k] + edges[k + 1:], [{v: [shift(e) for e in lst if e != k] for v, lst in rt.items()} for rt in rots]


def prune(n, edges, rot):
    """after deleting an edge a rotation may have only two edges left: then it is no rotation"""
    return {v: lst for v, lst in rot.items() if len(lst) > 2}


def key(sign, orders):
    return (tuple(sorted(sign.items())), tuple(tuple(o) for o in orders))


# ----------------------------------------------------------------------------------------------
def exhaustive(name, n, edges, rot, budget):
    m = len(edges)
    indep = lambda e, f: e != f and not (set(edges[e]) & set(edges[f]))
    part = [[f for f in range(m) if indep(e, f)] for e in range(m)]
    pairs = [(e, f) for e in range(m) for f in range(e + 1, m) if indep(e, f)]
    n_orders = 1
    for p in part:
        for k in range(2, len(p) + 1): n_orders *= k
    if n_orders > budget:
        return None
    t0 = time.time()
    accepted = set()
    passed_T = 0
    dummy = {pr: 1 for pr in pairs}
    for orders in itertools.product(*[itertools.permutations(p) for p in part]):
        orders = [list(o) for o in orders]
        if not printed_T(Pattern(n, edges, rot, dummy, orders)):      # (T) does not involve signs
            continue
        passed_T += 1
        for bits in itertools.product((1, -1), repeat=len(pairs)):
            sign = dict(zip(pairs, bits))
            if printed_K(Pattern(n, edges, rot, sign, orders)):
                accepted.add(key(sign, orders))
    enc = {key(s, o) for s, o in solutions(n, edges, rot)}
    same = accepted == enc
    print(f"  {name}: {n_orders * 2 ** len(pairs):,} abstract patterns "
          f"({n_orders:,} systems of orders, {passed_T:,} satisfy (T)); printed conditions accept "
          f"{len(accepted):,}, formula has {len(enc):,} solutions: {'SAME SET' if same else 'DIFFERENT'}"
          f"  [{time.time() - t0:.0f}s]", flush=True)
    return same


def randomised(name, n, edges, rot, rng, n_seeds, n_mut):
    from pysat.solvers import Solver
    t0 = time.time()
    seeds = solutions(n, edges, rot, limit=n_seeds)
    if not seeds:
        print(f"  {name}: the formula has no solution, nothing to change", flush=True)
        return True
    for s, o in seeds:
        assert printed(Pattern(n, edges, rot, s, o)), "a solution of the formula is rejected by the printed conditions"
    cnf, svars, ovars = formula_vars(n, edges, rot)
    pairs = sorted(svars)
    agree = yes = 0
    bad = []
    with Solver(name="cadical153", bootstrap_with=cnf.clauses) as solver:
        for _ in range(n_mut):
            s, o = rng.choice(seeds)
            s = dict(s); o = [list(x) for x in o]
            for _ in range(rng.choice((1, 1, 2, 3))):
                if rng.random() < 0.5:
                    pr = rng.choice(pairs); s[pr] = -s[pr]
                else:
                    e = rng.choice([e for e in range(len(edges)) if len(o[e]) >= 2])
                    i = rng.randrange(len(o[e]) - 1)
                    o[e][i], o[e][i + 1] = o[e][i + 1], o[e][i]
            a = printed(Pattern(n, edges, rot, s, o))
            b = solver.solve(assumptions=literals(svars, ovars, s, o))
            agree += a == b; yes += b
            if a != b: bad.append((s, o, a, b))
    ok = not bad
    print(f"  {name}: {len(seeds):,} solutions of the formula all accepted; {n_mut:,} changed patterns, "
          f"{yes:,} still solutions, verdicts equal in {agree:,}: {'AGREE' if ok else 'DISAGREE'}"
          f"  [{time.time() - t0:.0f}s]", flush=True)
    return ok


if __name__ == "__main__":
    if "big" in sys.argv:
        # the smallest dumbbell and the smallest theta graph of the list of cases (the smallest figure-eight is in small_graphs)
        good = True
        for name, (n, edges, rots) in (("two triangles joined by an edge", graphs.dumbbell(3, 3, 1)),
                                       ("theta graph with paths of 1, 2, 4 edges", graphs.theta(1, 2, 4))):
            for i, rot in enumerate(rots):
                good &= exhaustive(f"{name}, rotation {i}", n, edges, prune(n, edges, rot), budget=10 ** 7)
        print("RESULT:", "same sets" if good else "DISAGREEMENT FOUND")
        sys.exit(0 if good else 1)
    quick = "quick" in sys.argv
    rng = random.Random(20261126)
    good = True
    print("exhaustive comparison (every abstract pattern)")
    for name, (n, edges, rots) in small_graphs():
        for i, rot in enumerate(rots):
            res = exhaustive(name + (f", rotation {i}" if len(rots) > 1 else ""), n, edges, prune(n, edges, rot),
                             budget=3000 if quick else 60000)
            if res is None:
                print(f"  {name}: skipped (too many systems of orders)")
            else:
                good &= res
    print("random comparison (solutions of the formula, changed in one to three places)")
    for name, (n, edges, rots) in list(small_graphs()) + list(larger_graphs()):
        for i, rot in enumerate(rots):
            good &= randomised(name + (f", rotation {i}" if len(rots) > 1 else ""), n, edges, prune(n, edges, rot),
                               rng, 50 if quick else 400, 300 if quick else 3000)
    print("RESULT:", "the printed conditions and the formula agree in every test" if good else "DISAGREEMENT FOUND")
    sys.exit(0 if good else 1)
