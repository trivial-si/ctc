#!/usr/bin/env python3
"""Test 6 of Section 3.3: statement (E) of the paper, by exhaustive comparison with the direct
implementation.

(E) says: every abstract pattern that satisfies (T) and (K) can be extended to a solution of the
formula.  (E) is proved in Lean for the formal statement of the conditions (lean/formula).  This
script is independent of that proof: it compares the formulas of the Python program with
tests/literal_check.py, the conditions as printed in the paper.  The formula of a case is made of
statements (thrackle/conditions.py), which thrackle/boolexpr.py turns into clauses.  For each of
the 296 cases the script checks:

  1. Clauses.  Every variable of the formula stands for one sub-expression of the statements.
     Every clause is either true for all values of the parts of a sub-expression when the
     variable of that sub-expression is given its value (a defining clause), or it is the clause
     of a statement and true whenever that statement is true.  So an assignment of the pattern
     and colour variables that makes all statements true extends to a solution of the formula.

  2. (K1), (K2).  A statement of (K1) or (K2) contains only variables of the edges named in its
     label: the cut edge r and three edges at z, or r and the two edges of each of two paths.
     These at most five edges form a small graph, with the rotations of the large graph restricted
     to it.  For EVERY abstract pattern of the small graph (all signs, all linear orders) the
     truth value of the statement is compared with the verdict of tests/literal_check.py
     (`cut_parts`, written from the text of the paper) for the same instance.  An instance of
     (K1) or (K2) as printed refers to these edges only, so this covers every pattern of the
     large graph.

  3. (T).  A statement of a triangle (u; e1, e2; r) is one equation, for an edge e and either an
     edge f that crosses e or the head of e.  It contains the colour unknown of its point, the
     colour unknown at the tail of e, and variables of the orders along e1, e2, r and e.  For
     every system of linear orders on these at most five edges and all colours it is compared
     with the equation
         colour of the point + colour at the tail = number of sides of the triangle that e meets
                                                    before the point            (modulo 2),
     decided directly from Definition 2.2 (`equation` below).  The names of the colour unknowns
     are checked too: per triangle, one unknown for every vertex other than u, one for every pair
     of crossing edges, and a free one for every edge at u.  That (T) as printed gives a solution
     of these equations is a short argument: for an edge with its tail at u, take for the free
     unknown the colour at the head plus the number of sides that the edge meets.

  4. Orders.  The two statements for three edges f, g, h that cross e are true for all six
     orders of f, g, h along e.

Statements on the same small graph with the same roles of its edges are compared with one table
of the direct implementation; statements that are equal after renaming are compared once.  The
formula is rebuilt from the statements that were examined, and its digest is compared with that
of the certified formula.

What this does not check: tests/literal_check.py and `equation` themselves (they are the
reference), this script, and the two facts quoted above (that an instance of (K) refers to its
edges only, and the argument for the free unknowns).

usage:  python3 tests/exhaustive_check.py [-j WORKERS] [N ...]        default: N = 5 .. 14
Needs Python 3 only.  With 8 workers about 12 minutes.  Recorded output: data/exhaustive_check.txt
"""
import hashlib, itertools, sys, time
from multiprocessing import Pool
import common                                       # noqa: F401   (puts the repository on the path)
from thrackle import graphs, boolexpr
from thrackle.conditions import orders_and_cuts, triangles
from thrackle.formula import dimacs
from formulas import recorded
import literal_check as lit


# ----------------------------------------------------------------------------------------------
# 1. Clauses
# ----------------------------------------------------------------------------------------------
_valid = {}


def defining_clause(op, kids, clause, g):
    """Is the clause true for all values of the parts when the variable g has the value of the
    sub-expression?  kids: the literals of its parts (op "and" or "xor"; none for a constant, where
    op is the constant).  Decided by trying all values; remembered by shape."""
    names = {}
    for l in kids: names.setdefault(abs(l), len(names))
    if any(abs(l) != g and abs(l) not in names for l in clause): return False
    shape = (op, tuple((names[abs(l)], l > 0) for l in kids),
             tuple(sorted((names.get(abs(l), -1), l > 0) for l in clause)))
    if shape not in _valid:
        ok = True
        for vals in itertools.product((False, True), repeat=len(names)):
            lits = [vals[i] == pos for i, pos in shape[1]]
            out = op if isinstance(op, bool) else all(lits) if op == "and" else lits[0] != lits[1]
            if not any((out if i < 0 else vals[i]) == pos for i, pos in shape[2]): ok = False; break
        _valid[shape] = ok
    return _valid[shape]


def clause_check(cnf, statements):
    """Returns (number of defining clauses, number of statement clauses, clauses that are neither)."""
    nodes, stack = {}, list(statements)
    while stack:
        x = stack.pop()
        if x.id in nodes: continue
        nodes[x.id] = x
        if x.op in ("not", "and", "xor"): stack.extend(x.args)
    assert sorted(cnf.var.values()) == list(range(1, cnf.nv + 1)), "a variable without a sub-expression, or two with one"
    node_of = {v: nodes[i] for i, v in cnf.var.items()}
    assert all(n.op in ("const", "var", "and", "xor") for n in node_of.values())

    def lit_of(n):                                  # KeyError: the sub-expression has no variable
        return -lit_of(n.args[0]) if n.op == "not" else cnf.var[n.id]

    def has_var(n):
        return (n.args[0] if n.op == "not" else n).id in cnf.var

    allowed = set()                                 # the clauses of the statements
    stack = list(statements)
    while stack:
        s = stack.pop()
        if s.op == "const" and s.args[0]: continue  # the statement "true"
        if s.op == "and": stack.extend(s.args); continue        # true exactly if all its parts are
        if s.op == "not" and s.args[0].op == "and" and all(has_var(a) for a in s.args[0].args):
            allowed.add(frozenset(-lit_of(a) for a in s.args[0].args))      # true exactly if some part is false
        if has_var(s): allowed.add(frozenset([lit_of(s)]))
    defining = stated = 0
    neither = []
    for clause in cnf.clauses:
        ok = False
        for l in clause:
            n = node_of[abs(l)]
            if n.op == "var": continue
            if n.op == "const": op, kids = n.args[0], []
            else: op, kids = n.op, [lit_of(a) for a in n.args]
            if defining_clause(op, kids, clause, abs(l)): ok = True; break
        if ok: defining += 1
        elif frozenset(clause) in allowed: stated += 1
        else: neither.append(clause)
    return defining, stated, neither


# ----------------------------------------------------------------------------------------------
# Statements as expressions over the edges of a small graph
# ----------------------------------------------------------------------------------------------
def small_graph(edges, rot, L, with_rotations=True):
    """The graph formed by the edges L, which get the names 0, 1, ... in this order; the vertices are
    named in the order in which they occur; rotations are those of the large graph, restricted."""
    vname = {}
    for e in L:
        for v in edges[e]: vname.setdefault(v, len(vname))
    ename = {e: i for i, e in enumerate(L)}
    ledges = tuple((vname[edges[e][0]], vname[edges[e][1]]) for e in L)
    lrot = {}
    if with_rotations:
        for v, new in vname.items():
            if sum(v in edges[e] for e in L) >= 3:
                cyc = [ename[e] for e in rot[v] if e in ename]
                k = cyc.index(min(cyc)); lrot[new] = tuple(cyc[k:] + cyc[:k])
    return len(vname), ledges, tuple(sorted(lrot.items())), vname, ename


def renamed(node, leaf, memo):
    """The expression with its variables renamed by `leaf` (name -> new name, or None if the variable
    must not occur), as nested tuples; the parts of "and" and "xor" are put in a fixed order."""
    if node.id in memo: return memo[node.id]
    if node.op == "const": out = ("const", node.args[0])
    elif node.op == "var":
        out = leaf(node.args[0])
        if out is None: raise ValueError(f"unexpected variable {node.args[0]}")
    elif node.op == "not": out = ("not", renamed(node.args[0], leaf, memo))
    else: out = (node.op,) + tuple(sorted((renamed(a, leaf, memo) for a in node.args), key=repr))
    memo[node.id] = out
    return out


def pattern_leaf(ename):
    """names of sign and order variables -> ("s", a, b): sgn(a, b) = +1;  ("o", e, f, g): f before g along e"""
    def leaf(name):
        kind, *nums = name.split("_")
        if kind not in ("s", "o") or not all(x.isdigit() for x in nums): return None
        nums = [int(x) for x in nums]
        if not all(x in ename for x in nums): return None       # an edge outside the small graph
        return (kind,) + tuple(ename[x] for x in nums)
    return leaf


def independent(ledges):
    m = len(ledges)
    ind = lambda a, b: a != b and not (set(ledges[a]) & set(ledges[b]))
    return [(a, b) for a in range(m) for b in range(a + 1, m) if ind(a, b)], [[b for b in range(m) if ind(a, b)] for a in range(m)]


# ----------------------------------------------------------------------------------------------
# Truth tables.  The patterns of a small graph are numbered: a linear order for every edge (the
# first edge counts most), then a sign for every independent pair, then (for a triangle) the two
# colours.  A truth table is an integer whose bit number i says what happens for pattern number i.
# ----------------------------------------------------------------------------------------------
class Tables:
    def __init__(self, ledges, signs, colours):
        self.pairs, parts = independent(ledges)
        if not signs: self.pairs = []
        self.perms = [list(itertools.permutations(p)) for p in parts]
        self.sizes = [len(p) for p in self.perms] + [2] * len(self.pairs) + [2] * colours
        self.total = 1
        for k in self.sizes: self.total *= k
        self.full = (1 << self.total) - 1
        self.leaves = {}

    def component(self, j, true_for):
        """the truth table of a statement about component number j alone"""
        stride = 1
        for k in self.sizes[j + 1:]: stride *= k
        block = (1 << stride) - 1
        unit = 0
        for d in range(self.sizes[j]):
            if true_for(d): unit |= block << (d * stride)
        period = self.sizes[j] * stride
        return unit * (self.full // ((1 << period) - 1))

    def of(self, expr, memo=None):
        """the truth table of an expression"""
        if memo is None: memo = {}                  # sub-expressions of this expression, by identity
        key = id(expr)
        if key in memo: return memo[key]
        op = expr[0]
        if op in ("o", "s", "c"):
            if expr not in self.leaves: self.leaves[expr] = self.leaf(expr)
            out = self.leaves[expr]
        elif op == "const": out = self.full if expr[1] else 0
        elif op == "not": out = self.full ^ self.of(expr[1], memo)
        elif op == "and":
            out = self.full
            for a in expr[1:]: out &= self.of(a, memo)
        elif op == "xor": out = self.of(expr[1], memo) ^ self.of(expr[2], memo)
        else: raise ValueError(op)
        memo[key] = out
        return out

    def leaf(self, expr):
        if expr[0] == "o":                          # f before g along e
            _, e, f, g = expr
            return self.component(e, lambda d: self.perms[e][d].index(f) < self.perms[e][d].index(g))
        if expr[0] == "s":                          # sgn(a, b) = +1; the first value of a sign is +1
            _, a, b = expr
            j = len(self.perms) + self.pairs.index((min(a, b), max(a, b)))
            return self.component(j, lambda d: (d == 0) == (a < b))
        j = len(self.sizes) - 2 + ("tail", "point").index(expr[1])     # colours: tail, then point; first value False
        return self.component(j, lambda d: d == 1)


# ----------------------------------------------------------------------------------------------
# 2. (K1) and (K2): the direct implementation on all patterns of the small graph
# ----------------------------------------------------------------------------------------------
def canon(label):                                   # as in tests/constraint_check.py
    if label[0] == "K1":
        es = list(label[3:]); i = es.index(min(es))
        return label[:3] + tuple(es[i:] + es[:i])
    r, z, e1, e2, w, f1, f2 = label[1:]
    return ("K2", r) + tuple(sorted([(z, min(e1, e2), max(e1, e2)), (w, min(f1, f2), max(f1, f2))]))


def reference_K(structure):
    """The truth table of the instance of (K1) or (K2) in tests/literal_check.py, over all patterns of
    the small graph; None if that program has no such instance for some pattern."""
    nv, ledges, lrot, label = structure
    T = Tables(ledges, signs=True, colours=0)
    want = canon(label)
    lrot = {v: list(c) for v, c in lrot}
    signs = [dict(zip(T.pairs, s)) for s in itertools.product((1, -1), repeat=len(T.pairs))]
    bits = bytearray((T.total + 7) // 8)
    i = 0
    for orders in itertools.product(*T.perms):
        P = lit.Pattern(nv, ledges, lrot, signs[0], [list(o) for o in orders])
        for sign in signs:
            P.sign = sign
            found = [ok for lab, ok in lit.cut_parts(P, 0, triples=True) if canon(lab) == want]
            if len(found) != 1: return T, None
            if found[0]: bits[i >> 3] |= 1 << (i & 7)
            i += 1
    assert i == T.total
    return T, int.from_bytes(bits, "little")


# ----------------------------------------------------------------------------------------------
# 3. (T): one equation
# ----------------------------------------------------------------------------------------------
def equation(ledges, pos, u, e1, e2, r, e, f, c_tail, c_point):
    """The equation of the triangle (u; e1, e2; r) for the edge e and its crossing with f (or its
    head, if f is None): the colour of the point and the colour at the tail of e differ exactly if
    e meets an odd number of sides of the triangle before the point.  Definition 2.2: e meets the
    side on r if it crosses r between e1 and e2, and the side on e_i if it crosses e_i between u
    and r."""
    ind = lambda a, b: a != b and not (set(ledges[a]) & set(ledges[b]))
    def meets(s):
        if s == r:
            lo, hi = sorted((pos[r][e1], pos[r][e2]))
            return lo < pos[r][e] < hi
        return pos[s][e] < pos[s][r] if ledges[s][0] == u else pos[s][r] < pos[s][e]
    met = 0
    for s in (e1, e2, r):
        if ind(e, s) and meets(s) and (f is None or pos[e][s] < pos[e][f]): met += 1
    return (c_tail != c_point) == (met % 2 == 1)


def reference_T(structure):
    """The truth table of `equation` over all systems of orders of the small graph and all colours."""
    ledges, (u, e1, e2, r, e, f) = structure
    T = Tables(ledges, signs=False, colours=2)
    bits = bytearray((T.total + 7) // 8)
    i = 0
    for orders in itertools.product(*T.perms):
        pos = [{b: k for k, b in enumerate(o)} for o in orders]
        for c_tail in (False, True):
            for c_point in (False, True):
                if equation(ledges, pos, u, e1, e2, r, e, f, c_tail, c_point): bits[i >> 3] |= 1 << (i & 7)
                i += 1
    assert i == T.total
    return T, int.from_bytes(bits, "little")


def check(item):
    """One small graph with roles and all the statements on it: (kind, number of patterns, number
    of statements, how many of them differ from the reference, reference missing?, seconds)."""
    kind, structure, exprs = item
    t0 = time.time()
    if kind == "order":         # 4. true for all six orders of the edges 1, 2, 3 along the edge 0
        T = Tables(((0, 1), (2, 3), (4, 5), (6, 7)), signs=False, colours=0)
        ref = T.full
    else:
        T, ref = (reference_K if kind == "K" else reference_T)(structure)
    differ = sum(1 for x in exprs if ref is None or T.of(x) != ref)
    return kind, structure, T.total, len(exprs), differ, ref is None, time.time() - t0


# ----------------------------------------------------------------------------------------------
# One case: its clauses, and its statements sorted by small graph
# ----------------------------------------------------------------------------------------------
def case(job):
    N, tag, n, edges, rot = job
    edges = [tuple(e) for e in edges]
    boolexpr.reset()
    lab1, lab2 = [], []
    S, O, cuts = orders_and_cuts(n, edges, rot, labels=lab1)
    tri = triangles(n, edges, rot, S, O, labels=lab2)
    labels, statements = lab1 + lab2, cuts + tri
    assert len(labels) == len(statements)
    cnf = boolexpr.CNF()
    for c in statements: cnf.assert_true(c)         # as thrackle/formula.py
    certified = hashlib.sha256(dimacs(cnf).encode()).hexdigest() == recorded().get(f"n{N}/{tag}.cnf")
    defining, stated, neither = clause_check(cnf, statements)

    found = {}                                      # (kind, small graph with roles) -> {expression: number of statements}
    problems = []
    for label, st in zip(labels, statements):
        try:
            if label[0] == "order":
                e, f, g, h = label[1:]
                kind, structure, expr = "order", (), renamed(st, pattern_leaf({e: 0, f: 1, g: 2, h: 3}), {})
            elif label[0] in ("K1", "K2"):
                L = list(dict.fromkeys((label[1],) + label[3:6] if label[0] == "K1" else (label[1], label[3], label[4], label[6], label[7])))
                nv, ledges, lrot, vname, ename = small_graph(edges, rot, L)
                if label[0] == "K1":
                    local = ("K1", 0, vname[label[2]]) + tuple(ename[x] for x in label[3:])
                else:
                    r, z, e1, e2, w, f1, f2 = label[1:]
                    local = ("K2", 0, vname[z], ename[e1], ename[e2], vname[w], ename[f1], ename[f2])
                kind, structure, expr = "K", (nv, ledges, lrot, local), renamed(st, pattern_leaf(ename), {})
            else:
                u, e1, e2, r, e, f = label[1:]
                L = [e1, e2, r, e] + ([f] if f >= 0 else [])
                _, ledges, _, vname, ename = small_graph(edges, rot, L, with_rotations=False)
                tname = f"i_{u}_{e1}_{e2}_{r}"
                tail, head = edges[e]
                c_tail = f"in_{tname}_v{tail}" if tail != u else f"st_{tname}_{tail}_{e}"
                if f >= 0: c_point = f"in_{tname}_x{min(e, f)}_{max(e, f)}"
                else: c_point = f"in_{tname}_v{head}" if head != u else f"st_{tname}_{head}_{e}"
                assert c_tail != c_point
                orders_only = pattern_leaf(ename)
                def leaf(name, c_tail=c_tail, c_point=c_point, orders_only=orders_only):
                    if name == c_tail: return ("c", "tail")
                    if name == c_point: return ("c", "point")
                    out = orders_only(name)
                    return out if out is not None and out[0] == "o" else None       # no signs in (T)
                roles = (vname[u], ename[e1], ename[e2], ename[r], ename[e], ename[f] if f >= 0 else None)
                kind, structure, expr = "T", (ledges, roles), renamed(st, leaf, {})
        except (ValueError, KeyError) as err:
            problems.append(f"{label}: {err}")
            continue
        d = found.setdefault((kind, structure), {})
        d[expr] = d.get(expr, 0) + 1
    count = {k: sum(1 for l in labels if l[0] == k) for k in ("order", "K1", "K2", "T")}
    return N, tag, cnf.nv, len(cnf.clauses), certified, defining, stated, len(neither), count, found, problems


def patterns(kind, structure):
    if kind == "order": return 6
    return Tables(structure[1] if kind == "K" else structure[0], signs=kind == "K", colours=0 if kind == "K" else 2).total


if __name__ == "__main__":
    argv = sys.argv[1:]
    workers = 1
    if argv[:1] == ["-j"]: workers = int(argv[1]); argv = argv[2:]
    sizes = [int(a) for a in argv] or list(range(5, 15))
    t0 = time.time()
    jobs = [(N, tag, n, edges, rot) for N in sizes for tag, n, edges, rot in graphs.instances(N)]
    found, bad = {}, 0
    totals = {"order": 0, "K1": 0, "K2": 0, "T": 0}
    print("1. the clauses of each case, and its statements")
    with Pool(workers) as pool:
        for N, tag, nv, nc, certified, defining, stated, neither, count, fnd, problems in pool.imap(case, jobs):
            for key, d in fnd.items():
                dd = found.setdefault(key, {})
                for expr, k in d.items(): dd[expr] = dd.get(expr, 0) + k
            for k in totals: totals[k] += count[k]
            ok = certified and not neither and not problems and defining + stated == nc
            bad += not ok
            print(f"n{N}/{tag:26s} {nc:7d} clauses: {defining} defining, {stated} of statements, {neither} neither; "
                  f"statements: orders {count['order']}, (K1) {count['K1']}, (K2) {count['K2']}, (T) {count['T']}; "
                  f"formula {'as certified' if certified else 'NOT THE CERTIFIED ONE'}  {'ok' if ok else 'PROBLEM'}", flush=True)
            for p in problems[:5]: print("    a statement with a variable that it should not contain:", p, flush=True)
        names = (("order", "orders"), ("K", "(K1) and (K2)"), ("T", "(T)"))
        print(f"\n{len(jobs)} cases, {sum(totals.values()):,} statements: orders {totals['order']:,}, (K1) {totals['K1']:,}, "
              f"(K2) {totals['K2']:,}, (T) {totals['T']:,}")
        for kind, name in names:
            keys = [k for k in found if k[0] == kind]
            print(f"  {name}: {len(keys)} small graphs with roles, {sum(len(found[k]) for k in keys)} different statements after renaming")
        print("\n2. to 4. every different statement, on all patterns of its small graph")
        items = sorted(((kind, structure, list(d)) for (kind, structure), d in found.items()),
                       key=lambda it: -patterns(it[0], it[1]))
        done = {k: [0, 0, 0, 0] for k, _ in names}  # small graphs, patterns, statements, statements that differ
        for kind, structure, total, n_exprs, differ, missing, dt in pool.imap_unordered(check, items, chunksize=1):
            d = done[kind]; d[0] += 1; d[1] += total; d[2] += n_exprs; d[3] += differ
            if differ:
                bad += 1
                print(f"  DIFFERENT ({kind}) {structure}: {differ} of {n_exprs} statements"
                      + (" (the direct implementation has no such instance)" if missing else ""), flush=True)
            elif dt > 120:
                print(f"  ({kind}) {n_exprs} statements on a small graph with {total:,} patterns: same  [{dt:.0f}s]", flush=True)
    for kind, name in names:
        g, p, s, d = done[kind]
        print(f"{name}: {g} small graphs with roles, {p:,} patterns in all, {s} different statements, different from the reference: {d}")
    print(f"time {time.time() - t0:.0f}s")
    print("RESULT:", "every clause is accounted for, and every statement is equal to its instance in the direct implementation"
          if not bad else f"PROBLEMS FOUND ({bad})")
    sys.exit(1 if bad else 0)
