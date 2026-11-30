"""Conditions (K) and (T) of the paper as Boolean constraints on an abstract pattern.

Input: a graph (n, edges, rot) as in graphs.py.  Unknowns of an abstract pattern with that rotation
system:

    S[e, f]     for independent edges e < f:        sgn(e, f) = +1
    O[e, f, g]  for an edge e and f < g in I(e):    f <_e g      (f before g along e)

`orders_and_cuts` creates these unknowns and returns, as a list of Boolean expressions, the
statements "every <_e is a linear order" and condition (K) for every edge r.
`triangles` returns condition (T) for every triangle, with its own unknowns for the colours.
Both take an optional list `labels`, to which they append one label for every statement they return:
("order", e, f, g, h), ("K1", r, z, a, b, c), ("K2", r, z, e1, e2, w, f1, f2), and for a triangle
("T", u, e1, e2, r, e, f) for the colour of the crossing of e with f, or with -1 in place of f for
the colour at the head of e.  The labels are used by the tests only and have no influence on the
statements.

The statements are generated in a fixed order.  That order determines the numbering of the
variables of the formula, and the certificates belong to the formulas with exactly that numbering,
so a change of the order changes the files (formulas.py compares their digests with the certified
ones).
"""
import itertools
from .boolexpr import Bool, BoolVal, If, Not, And, Or, Xor, Sum, IntVal


def orders_and_cuts(n, edges, rot, labels=None):
    m = len(edges)
    indep = lambda e, f: e != f and not (set(edges[e]) & set(edges[f]))
    part = [[f for f in range(m) if indep(e, f)] for e in range(m)]          # I(e)
    S = {(e, f): Bool(f"s_{e}_{f}") for e in range(m) for f in range(e + 1, m) if indep(e, f)}
    O = {(e, f, g): Bool(f"o_{e}_{f}_{g}") for e in range(m) for f, g in itertools.combinations(part[e], 2)}
    sgn = lambda e, f: If(S[(e, f)], 1, -1) if e < f else If(S[(f, e)], -1, 1)
    def before(e, f, g):        # f <_e g
        return O[(e, f, g)] if f < g else Not(O[(e, g, f)])
    cons = []

    # every <_e is a linear order: no three edges are ordered cyclically
    for e in range(m):
        for f, g, h in itertools.combinations(part[e], 3):
            a, b, c = O[(e, f, g)], O[(e, g, h)], O[(e, f, h)]
            cons.append(Or(Not(a), Not(b), c)); cons.append(Or(a, b, Not(c)))
            if labels is not None: labels += [("order", e, f, g, h)] * 2

    edges_at = {u: [e for e in range(m) if u in edges[e]] for u in range(n)}
    def ccw_from(u, r):         # the other edges at u, counterclockwise, starting after r
        lst = rot[u] if u in rot else edges_at[u]
        i = lst.index(r)
        return lst[i + 1:] + lst[:i]

    # condition (K) for the edge r from x to y
    for r in range(m):
        x, y = edges[r]
        # The end of the leg of e attached to z (Definition 2.4).  The cyclic order of the leg ends
        # has four stretches: 0 the left side of r, 1 the corner y, 2 the right side, 3 the corner x.
        #   ("fix", stretch, position)   a leg that ends at a corner; positions run clockwise
        #   ("var", on the left side?, e)   a leg that ends on a side of r, which side depends on sgn(e, r)
        legs = {}
        for e, (a, b) in enumerate(edges):
            if e == r: continue
            if a in (x, y) or b in (x, y):
                u = a if a in (x, y) else b
                z = b if u == a else a
                lst = ccw_from(u, r)
                legs[(e, z)] = ("fix", 3 if u == x else 1, len(lst) - lst.index(e))
            else:
                for z, is_tail in ((a, True), (b, False)):
                    s = sgn(e, r)                       # +1: e crosses r from left to right
                    left = (s == 1) if is_tail else (s == -1)
                    legs[(e, z)] = ("var", left, e)
        def lt(P, Q):
            """the leg end P comes before Q in the listing: left side from x to y, corner y, right
            side from y to x, corner x"""
            if P[0] == "fix" and Q[0] == "fix":
                return BoolVal((P[1], P[2]) < (Q[1], Q[2]))
            if P[0] == "fix":           # Q is on a side: stretch 0 if left, 2 if right
                return If(Q[1], BoolVal(P[1] < 0), BoolVal(P[1] < 2))
            if Q[0] == "fix":
                return If(P[1], BoolVal(0 < Q[1]), BoolVal(2 < Q[1]))
            e, f = P[2], Q[2]
            if e == f:
                return And(P[1], Not(Q[1]))
            bf = before(r, e, f)
            return If(And(P[1], Q[1]), bf, If(And(Not(P[1]), Not(Q[1])), Not(bf), P[1]))
        def between(a, b, c):
            """c in (a, b): c comes strictly between a and b on the way from a to b"""
            return If(lt(a, b), And(lt(a, c), lt(c, b)), Or(lt(a, c), lt(c, b)))
        def on_leg(e, z, f):
            """f meets the leg of e attached to z"""
            a, b = edges[e]
            if a in (x, y) or b in (x, y): return BoolVal(True)
            bf = before(e, f, r)
            return bf if z == a else Not(bf)
        by_vertex = {}
        for (e, z) in legs: by_vertex.setdefault(z, []).append(e)
        chords = [(z, e1, e2) for z, es in by_vertex.items() for e1, e2 in itertools.combinations(es, 2)]
        def orient(e, v, outward):
            away = 1 if v == edges[e][0] else -1
            return away if outward else -away
        # (K1): the legs at a vertex z reach the boundary in the order of the rotation at z
        for z, es in by_vertex.items():
            if len(es) >= 3:
                order_z = [e for e in (rot[z] if z in rot else edges_at[z]) if e in es]
                for i, j, k in itertools.combinations(range(len(order_z)), 3):
                    cons.append(between(legs[(order_z[i], z)], legs[(order_z[k], z)], legs[(order_z[j], z)]))
                    if labels is not None: labels.append(("K1", r, z, order_z[i], order_z[j], order_z[k]))
        # (K2): two legs at z form the path A from P1 to P2, two legs at w the path B from Q1 to Q2.
        # Every pair of paths is taken once, in one direction each: reversing a path, or exchanging
        # the two paths, changes the sign of both sides of the identity.
        for (z, e1, e2), (w, f1, f2) in itertools.combinations(chords, 2):
            if z == w: continue
            P1, P2, Q1, Q2 = legs[(e1, z)], legs[(e2, z)], legs[(f1, w)], legs[(f2, w)]
            terms = []
            for (e, oe) in ((e1, orient(e1, z, False)), (e2, orient(e2, z, True))):
                for (f, of) in ((f1, orient(f1, w, False)), (f2, orient(f2, w, True))):
                    if not indep(e, f): continue
                    terms.append(If(And(on_leg(e, z, f), on_leg(f, w, e)), sgn(e, f) * (oe * of), 0))
            i3, i4 = between(P1, P2, Q1), between(P1, P2, Q2)          # Q1 in (P1, P2), Q2 in (P1, P2)
            want = If(i3 == i4, 0, If(i3, 1, -1))
            cons.append((Sum(terms) if terms else IntVal(0)) == want)
            if labels is not None: labels.append(("K2", r, z, e1, e2, w, f1, f2))
    return S, O, cons


def triangles(n, edges, rot, S, O, labels=None):
    """Condition (T) for every triangle (u; e1, e2; r): colours for the vertices other than u and for
    the crossing points of the other edges, such that along every other edge the colour changes
    exactly where the edge meets a side of the triangle."""
    m = len(edges)
    indep = lambda e, f: e != f and not (set(edges[e]) & set(edges[f]))
    def before(e, f, g):        # f <_e g
        return O[(e, f, g)] if f < g else Not(O[(e, g, f)])
    edges_at = {u: [e for e in range(m) if u in edges[e]] for u in range(n)}
    cons = []
    for u in range(n):
        for e1, e2 in itertools.combinations(edges_at[u], 2):
            for r in range(m):
                if not (indep(r, e1) and indep(r, e2)): continue
                T = (e1, e2, r)
                tag = f"i_{u}_{e1}_{e2}_{r}"
                def meets(s, f):
                    """the edge f meets the edge s of the triangle on the triangle (Definition 2.2)"""
                    if s == r:                              # between e1 and e2 along r
                        return Xor(before(r, e1, f), before(r, e2, f))
                    return before(s, f, r) if edges[s][0] == u else before(s, r, f)     # between u and r along s
                start_free = {}         # colour with which an edge at the corner vertex u starts (no condition)
                vin = {}                # colour of a vertex other than u
                def colour_of_end(z, e):
                    if z == u:
                        if (z, e) not in start_free: start_free[(z, e)] = Bool(f"st_{tag}_{z}_{e}")
                        return start_free[(z, e)]
                    if z not in vin: vin[z] = Bool(f"in_{tag}_v{z}")
                    return vin[z]
                cin = {}                # colour of the crossing point of two edges that are not in the triangle
                for e in range(m):
                    if e in T: continue
                    z1, z2 = edges[e]
                    start = colour_of_end(z1, e)
                    sides = [s for s in T if indep(e, s)]
                    hit = {s: meets(s, e) for s in sides}
                    for f in range(m):
                        if f in T or not indep(e, f): continue
                        key = (min(e, f), max(e, f))
                        if key not in cin:
                            cin[key] = Bool(f"in_{tag}_x{key[0]}_{key[1]}")
                        acc = start     # colour at the crossing with f: start, changed at every side met before f
                        for s in sides:
                            acc = Xor(acc, And(hit[s], before(e, s, f)))
                        cons.append(cin[key] == acc)
                        if labels is not None: labels.append(("T", u, e1, e2, r, e, f))
                    acc = start         # colour at the head: start, changed at every side that e meets
                    for s in sides:
                        acc = Xor(acc, hit[s])
                    cons.append(colour_of_end(z2, e) == acc)
                    if labels is not None: labels.append(("T", u, e1, e2, r, e, -1))
    return cons
