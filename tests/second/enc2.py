#!/usr/bin/env python3
"""
enc2.py -- clean-room second encoder for the conditions of ENCODING.md, Sections 1 to 4.

Written only from the text of ENCODING.md (Sections 1-4).  No other file of the project was read.

Input : number of vertices n, list of directed edges (tail, head), and for every vertex of
        degree >= 3 its counterclockwise rotation (cyclic list of incident edge indices).
Output: an Encoding object with
          .clauses    list of clauses (lists of non-zero ints)
          .nv         number of variables
          .data       list of the data variables (sign variables, then order variables)
          .S[(e,f)]   e < f independent: variable "sgn(e,f) = +1"
          .O[(e,f,g)] f < g both independent of e: variable "f <_e g"

Conditions encoded (selectable with `parts`):
   A   orders are linear
   B   cutting along an edge r, for every r:  B1 (star) and B2 (chord identity)
   C   triangles separate, triangle types i and v   (type e is NOT encoded)

Translation to clauses (all my own):
   * Boolean sub-expressions: AND / XOR gates with constant folding and hash-consing (Tseitin,
     both directions).
   * B2: each term of the sum is split into p = present & positive and n = present & negative.
     The identity  sum(p) - sum(n) = u - v  is rewritten as  sum(p) + v = sum(n) + u ; both sides
     are counted in unary ("at least j" gates built by the recurrence
     ge[i][j] = ge[i-1][j] | (ge[i-1][j-1] & x_i)) and the two unary numbers are forced equal
     threshold by threshold.
   * C: every colour statement is a parity constraint
        start(e) xor colour(point) xor  XOR_{s in T} (onside(s,e) & s <_e f)  = 0
     written directly as the 2^(k-1) clauses forbidding the odd assignments (k <= 5 here).
"""
from itertools import combinations

TRUE = 10 ** 9
FALSE = -TRUE


class Builder:
    """CNF under construction.  Literals are non-zero ints; TRUE / FALSE are folded away."""

    def __init__(self):
        self.nv = 0
        self.clauses = []
        self._and = {}
        self._xor = {}
        self.contradiction = False

    def new(self):
        self.nv += 1
        return self.nv

    def add(self, lits):
        out = []
        seen = set()
        for l in lits:
            if l == TRUE:
                return
            if l == FALSE:
                continue
            if -l in seen:
                return
            if l not in seen:
                seen.add(l)
                out.append(l)
        if not out:
            # empty clause: make the formula unsatisfiable in a solver-independent way
            v = self.new()
            self.clauses.append([v])
            self.clauses.append([-v])
            self.contradiction = True
            return
        self.clauses.append(out)

    def AND(self, *lits):
        s = set()
        for l in lits:
            if l == FALSE:
                return FALSE
            if l == TRUE:
                continue
            if -l in s:
                return FALSE
            s.add(l)
        if not s:
            return TRUE
        if len(s) == 1:
            return next(iter(s))
        key = tuple(sorted(s))
        g = self._and.get(key)
        if g is None:
            g = self.new()
            self._and[key] = g
            for l in key:
                self.clauses.append([-g, l])
            self.clauses.append([g] + [-l for l in key])
        return g

    def OR(self, *lits):
        return -self.AND(*[-l for l in lits])

    def XOR(self, a, b):
        if a == TRUE:
            return -b
        if a == FALSE:
            return b
        if b == TRUE:
            return -a
        if b == FALSE:
            return a
        if a == b:
            return FALSE
        if a == -b:
            return TRUE
        sign = 1
        if a < 0:
            a = -a
            sign = -sign
        if b < 0:
            b = -b
            sign = -sign
        if a > b:
            a, b = b, a
        g = self._xor.get((a, b))
        if g is None:
            g = self.new()
            self._xor[(a, b)] = g
            self.clauses.append([-g, a, b])
            self.clauses.append([-g, -a, -b])
            self.clauses.append([g, -a, b])
            self.clauses.append([g, a, -b])
        return sign * g

    def imp_eq(self, cond, a, c):
        """cond -> (a <-> c)"""
        self.add([-cond, -a, c])
        self.add([-cond, a, -c])

    def parity(self, lits, rhs):
        """assert XOR(lits) == rhs  (rhs in {0, 1})"""
        p = rhs
        cnt = {}
        for l in lits:
            if l == TRUE:
                p ^= 1
                continue
            if l == FALSE:
                continue
            if l < 0:
                p ^= 1
                l = -l
            cnt[l] = cnt.get(l, 0) ^ 1
        vs = sorted(v for v, c in cnt.items() if c)
        while len(vs) > 5:
            a = vs.pop()
            c = vs.pop()
            vs.append(self.XOR(a, c))  # positive literal, inputs are positive
            vs.sort()
        k = len(vs)
        if k == 0:
            if p == 1:
                self.add([])
            return
        for bits in range(1 << k):
            if bin(bits).count("1") % 2 != p:
                # forbid this assignment (bit i = value of vs[i])
                self.clauses.append([(-vs[i] if (bits >> i) & 1 else vs[i]) for i in range(k)])

    def unary(self, xs):
        """returns list g with g[j] = literal 'at least j of xs are true', j = 0 .. len(xs)"""
        g = [TRUE]
        for x in xs:
            new = [TRUE]
            for j in range(1, len(g) + 1):
                old_j = g[j] if j < len(g) else FALSE
                new.append(self.OR(old_j, self.AND(g[j - 1], x)))
            g = new
        return g

    def count_equal(self, left, right):
        """assert  #true(left) == #true(right)"""
        cl = sum(1 for l in left if l == TRUE)
        cr = sum(1 for l in right if l == TRUE)
        left = [l for l in left if l != TRUE and l != FALSE]
        right = [l for l in right if l != TRUE and l != FALSE]
        gl = self.unary(left)
        gr = self.unary(right)

        def ge(g, c, k):
            j = k - c
            if j <= 0:
                return TRUE
            if j >= len(g):
                return FALSE
            return g[j]

        top = max(cl + len(left), cr + len(right))
        for k in range(1, top + 1):
            a = ge(gl, cl, k)
            c = ge(gr, cr, k)
            self.add([-a, c])
            self.add([a, -c])


class Encoding:
    def __init__(self, n, edges, rot, parts="ABC", link=False):
        self.n = n
        self.edges = [tuple(e) for e in edges]
        self.m = m = len(self.edges)
        self.tail = [e[0] for e in self.edges]
        self.head = [e[1] for e in self.edges]
        self.inc = [[] for _ in range(n)]
        for i, (t, h) in enumerate(self.edges):
            assert t != h
            self.inc[t].append(i)
            self.inc[h].append(i)
        assert len({frozenset(e) for e in self.edges}) == m, "graph must be simple"
        self.rot = {v: list(c) for v, c in rot.items()}
        for v in range(n):
            if len(self.inc[v]) >= 3:
                assert sorted(self.rot[v]) == sorted(self.inc[v]), "rotation missing/wrong at %d" % v
        self.link = link
        self.b = b = Builder()
        self.ind = [[f for f in range(m) if self.indep(e, f)] for e in range(m)]
        # ---- data variables -------------------------------------------------------------
        self.S = {}
        for e in range(m):
            for f in self.ind[e]:
                if e < f:
                    self.S[(e, f)] = b.new()
        self.O = {}
        for e in range(m):
            for f, g in combinations(self.ind[e], 2):
                self.O[(e, f, g)] = b.new()
        self.data = list(self.S.values()) + list(self.O.values())
        self.sizes = {}
        c0 = len(b.clauses)
        if "A" in parts:
            self.cond_A()
        self.sizes["A"] = len(b.clauses) - c0
        c0 = len(b.clauses)
        if "B" in parts:
            for r in range(m):
                self.cond_B(r)
        self.sizes["B"] = len(b.clauses) - c0
        c0 = len(b.clauses)
        self.ntri = {"i": 0, "v": 0}
        if "C" in parts:
            self.cond_C()
        self.sizes["C"] = len(b.clauses) - c0
        self.clauses = b.clauses
        self.nv = b.nv

    # ---- basic notions ----------------------------------------------------------------------
    def indep(self, e, f):
        if e == f:
            return False
        return not ({self.tail[e], self.head[e]} & {self.tail[f], self.head[f]})

    def other(self, e, z):
        if self.tail[e] == z:
            return self.head[e]
        assert self.head[e] == z
        return self.tail[e]

    def sgn(self, e, f):
        """literal: sgn(e, f) = +1  (e passes from the left of f to the right of f)"""
        return self.S[(e, f)] if e < f else -self.S[(f, e)]

    def lt(self, e, f, g):
        """literal: f <_e g  (e meets f before g, going from the tail of e to its head)"""
        return self.O[(e, f, g)] if f < g else -self.O[(e, g, f)]

    # ---- Condition A -------------------------------------------------------------------------
    def cond_A(self):
        b = self.b
        for e in range(self.m):
            for f, g, h in combinations(self.ind[e], 3):
                x, y, z = self.lt(e, f, g), self.lt(e, g, h), self.lt(e, h, f)
                b.add([-x, -y, -z])  # not (f<g and g<h and h<f)
                b.add([x, y, z])  # not the reverse cycle (g<f and h<g and f<h)

    # ---- Condition B, for one cut edge r ---------------------------------------------------
    def cond_B(self, r):
        b = self.b
        n, inc, tail, head = self.n, self.inc, self.tail, self.head
        x, y = tail[r], head[r]

        def clockwise_after_r(v):
            others = [e for e in inc[v] if e != r]
            if len(others) <= 1:
                return others
            R = self.rot[v]
            i = R.index(r)
            ccw_after = R[i + 1:] + R[:i]  # the other edges, counterclockwise, starting just after r
            return ccw_after[::-1]  # clockwise, starting just after r

        at_y = clockwise_after_r(y)
        at_x = clockwise_after_r(x)

        # leg ends.  A leg is (edge, vertex it is attached to).
        # descriptor: ('c', segment, rank) for a leg ending at a corner (segment 1 = corner y,
        #             3 = corner x);  ('s', onL, e) for a leg ending on a side of r, where onL is
        #             the literal "this leg ends on the LEFT side of r".
        # circle, counterclockwise: segment 0 = left side (x -> y), 1 = corner y, 2 = right side
        # (y -> x), 3 = corner x.
        legs = {}
        for z in range(n):
            if z == x or z == y:
                continue
            for e in inc[z]:
                o = self.other(e, z)
                if o == y:
                    legs[(e, z)] = ("c", 1, at_y.index(e))
                elif o == x:
                    legs[(e, z)] = ("c", 3, at_x.index(e))
                else:
                    s = self.sgn(e, r)
                    # sgn(e,r)=+1: tail leg ends on the left, head leg on the right
                    legs[(e, z)] = ("s", s if tail[e] == z else -s, e)

        def before(P, Q):
            """literal: P comes before Q in the linear order got by cutting the circle at the
            beginning of the left side (at x)."""
            a, c = legs[P], legs[Q]
            if a[0] == "c" and c[0] == "c":
                return TRUE if (a[1], a[2]) < (c[1], c[2]) else FALSE
            if a[0] == "c":
                # P at a corner, Q on a side
                if a[1] == 1:
                    return -c[1]  # corner y precedes exactly the right side
                return FALSE  # corner x is last
            if c[0] == "c":
                if c[1] == 1:
                    return a[1]  # only the left side precedes corner y
                return TRUE
            pl, ql = a[1], c[1]
            ep, eq = a[2], c[2]
            if ep == eq:
                return pl  # the two legs of one edge are on opposite sides
            return b.OR(
                b.AND(pl, -ql),
                b.AND(pl, ql, self.lt(r, ep, eq)),  # both left: order along r from x to y
                b.AND(-pl, -ql, self.lt(r, eq, ep)),  # both right: order along r from y to x
            )

        def inside(P, X, Q):
            """literal: X lies strictly on the way from P to Q (counterclockwise)"""
            pX, XQ, QP = before(P, X), before(X, Q), before(Q, P)
            return b.OR(b.AND(pX, XQ), b.AND(XQ, QP), b.AND(QP, pX))

        verts = [z for z in range(n) if z != x and z != y]

        # B1 (star)
        for z in verts:
            if len(inc[z]) < 3:
                continue
            R = self.rot[z]
            for i, j, k in combinations(range(len(R)), 3):
                b.add([inside((R[i], z), (R[j], z), (R[k], z))])

        # B2 (chord identity)
        def onleg(e, z, f):
            """literal: the crossing of e with f lies on the leg of e at z"""
            if legs[(e, z)][0] == "c":
                return TRUE  # e adjacent to r: the leg is all of e
            return self.lt(e, f, r) if tail[e] == z else self.lt(e, r, f)

        for z, w in combinations(verts, 2):
            for e1, e2 in combinations(inc[z], 2):
                oe = {e1: (1 if head[e1] == z else -1), e2: (1 if tail[e2] == z else -1)}
                P1, P2 = (e1, z), (e2, z)
                for f1, f2 in combinations(inc[w], 2):
                    of = {f1: (1 if head[f1] == w else -1), f2: (1 if tail[f2] == w else -1)}
                    P3, P4 = (f1, w), (f2, w)
                    pos, neg = [], []
                    for e in (e1, e2):
                        for f in (f1, f2):
                            if not self.indep(e, f):
                                continue
                            present = b.AND(onleg(e, z, f), onleg(f, w, e))
                            sl = self.sgn(e, f)
                            if oe[e] * of[f] < 0:
                                sl = -sl
                            pos.append(b.AND(present, sl))
                            neg.append(b.AND(present, -sl))
                    u = inside(P1, P3, P2)
                    v = inside(P1, P4, P2)
                    # sum(pos) - sum(neg) = u - v
                    b.count_equal(pos + [v], neg + [u])

    # ---- Condition C -------------------------------------------------------------------------
    def cond_C(self):
        b = self.b
        m, inc, tail, head = self.m, self.inc, self.tail, self.head
        lt = self.lt
        # type i: two edges e1, e2 with common end u, and r independent of both
        for u in range(self.n):
            for e1, e2 in combinations(inc[u], 2):
                for r in range(m):
                    if not (self.indep(r, e1) and self.indep(r, e2)):
                        continue
                    v1, v2 = self.other(e1, u), self.other(e2, u)
                    first = lt(r, e1, e2)  # r meets e1 before e2
                    # corner e1 x r: far end of e1 is v1, far end of r is its tail if e1 comes
                    # first along r, else its head.  Same for e2.
                    eqs = [
                        (first, v1, tail[r]),
                        (first, v2, head[r]),
                        (-first, v1, head[r]),
                        (-first, v2, tail[r]),
                    ]

                    def onside(s, f, e1=e1, e2=e2, r=r, u=u):
                        if s == r:
                            # side of r between its crossings with e1 and e2
                            return b.XOR(lt(r, e1, f), lt(r, e2, f))
                        # s in (e1, e2): side between u and the crossing with r
                        return lt(s, f, r) if tail[s] == u else lt(s, r, f)

                    self.triangle((e1, e2, r), {u: (e1, e2)}, eqs, onside)
                    self.ntri["i"] += 1
        # type v: path g, r, h; g at the end x of r, h at the other end y, g and h independent
        for r in range(m):
            x, y = tail[r], head[r]
            for g in inc[x]:
                if g == r:
                    continue
                for h in inc[y]:
                    if h == r or not self.indep(g, h):
                        continue
                    eqs = [(TRUE, self.other(g, x), self.other(h, y))]

                    def onside(s, f, g=g, h=h, r=r, x=x, y=y):
                        if s == r:
                            return TRUE  # all of r is a side
                        if s == g:
                            return lt(g, f, h) if tail[g] == x else lt(g, h, f)
                        assert s == h
                        return lt(h, f, g) if tail[h] == y else lt(h, g, f)

                    sig = self.triangle((g, r, h), {x: (g, r), y: (r, h)}, eqs, onside)
                    if self.link and x in sig and y in sig:
                        # optional extra condition of Section 6 (NOT part of the main formula)
                        b.add([-sig[x], sig[y]])
                        b.add([sig[x], -sig[y]])
                    self.ntri["v"] += 1

    def triangle(self, tri, corners, eqs, onside):
        """
        tri     : the three edges of the triangle
        corners : dict  corner vertex -> (a, b), the two triangle edges at it in the listed order
        eqs     : list of (cond, v, w):  cond -> colour(v) = colour(w)   (crossing corners)
        onside  : (s, f) -> literal 'the crossing of f with the triangle edge s lies on the side of s'
        """
        b = self.b
        tail, head = self.tail, self.head
        T = set(tri)
        col = {v: b.new() for v in range(self.n) if v not in corners}
        for cond, v, w in eqs:
            b.imp_eq(cond, col[v], col[w])
        start = {}  # (edge, end vertex) -> colour with which the edge starts from that end
        sig = {}
        for z, (a, c) in corners.items():
            others = [e for e in self.inc[z] if e != a and e != c]
            if not others:
                continue
            R = self.rot[z]
            sweep = set()  # edges met in the counterclockwise sweep from a to c
            k = (R.index(a) + 1) % len(R)
            while R[k] != c:
                sweep.add(R[k])
                k = (k + 1) % len(R)
            sg = b.new()
            sig[z] = sg
            for e in others:
                start[(e, z)] = sg if e in sweep else -sg
        outer = [e for e in range(self.m) if e not in T]
        for e in outer:
            for z in (tail[e], head[e]):
                if z not in corners:
                    start[(e, z)] = col[z]
        point = {}
        for e in outer:
            for f in self.ind[e]:
                if f not in T and e < f:
                    point[(e, f)] = b.new()
        for e in outer:
            c_tail = start[(e, tail[e])]
            c_head = start[(e, head[e])]
            cross = [s for s in tri if self.indep(s, e)]
            flip = {s: onside(s, e) for s in cross}
            # colour reached at the head = colour with which e starts from the head
            b.parity([c_tail, c_head] + [flip[s] for s in cross], 0)
            for f in self.ind[e]:
                if f in T:
                    continue
                p = point[(e, f) if e < f else (f, e)]
                # colour reached at the crossing with f
                b.parity([c_tail, p] + [b.AND(flip[s], self.lt(e, s, f)) for s in cross], 0)
        return sig

    # ---- decoding ---------------------------------------------------------------------------
    def decode(self, model):
        """model: list of ints (pysat model) -> (sign dict over ordered pairs, order relation dict)"""
        val = {abs(l): (l > 0) for l in model}
        sign = {}
        for (e, f), v in self.S.items():
            s = 1 if val[v] else -1
            sign[(e, f)] = s
            sign[(f, e)] = -s
        less = {}
        for (e, f, g), v in self.O.items():
            less[(e, f, g)] = val[v]
            less[(e, g, f)] = not val[v]
        return sign, less


def encode(n, edges, rot, parts="ABC", link=False):
    return Encoding(n, edges, rot, parts=parts, link=link)
