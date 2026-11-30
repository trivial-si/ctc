#!/usr/bin/env python3
"""Conditions (T) and (K) constraint by constraint, on the graphs of the theorem.

For an instance (G, rho) and one abstract pattern (signs and linear orders) every statement that
thrackle/conditions.py writes is compared with the same statement of the paper as decided by
tests/literal_check.py (written from the text of Section 2, no code shared with conditions.py):

  (K1), (K2)  the truth value of the encoder's Boolean expression under the pattern (`evaluate`
              below: directly from the expression, no clauses and no solver), against the verdict
              of `cut_parts` for that triple of edges or that pair of paths;
  (T)         for every triangle: the encoder's statements for that triangle, turned into clauses
              by thrackle/boolexpr.py, have a solution in the colour unknowns when the pattern is
              fixed (SAT solver, the pattern as assumptions), against `triangle_ok`;
  orders      the encoder's statements "<_e is a linear order" must all be true, since the orders
              of every pattern used here are linear orders.

The truth value of every (K) and order statement is also computed a second way, through the
clauses that thrackle/boolexpr.py writes for the expression (SAT solver, the pattern as
assumptions); the two values must be equal ("expression against clauses").

The encoder's statements are built as thrackle/formula.py builds them (reset, orders_and_cuts,
triangles), with a label for each.  The two programs list the statements in their own ways, and
they are matched by label after these identifications (each leaves the truth of the statement
unchanged): a (K1) triple a, b, c may be rotated cyclically; in (K2) the two edges of a path may
be exchanged and the two paths may be exchanged (either changes the sign of both sides of the
identity); the two edges e1, e2 of a triangle may be exchanged.  A label that only one of the two
programs produces, or produces twice, is reported.  At a vertex with more than three legs
literal_check.py also decides (K1) for all legs at once; that verdict is compared with the
conjunction of the encoder's triples at that vertex ("(K1), all legs of a vertex").

Patterns:
  (a) on each of the 296 instances of the theorem (5 to 14 vertices): random signs and random
      linear orders.  Almost every triangle is violated by such a pattern.  For these instances
      the statements that were compared are also turned into the formula as in
      thrackle/formula.py, and its digest is compared with that of the certified formula.
  (b) on the 13- and 14-vertex graphs with one edge deleted (the graphs of random_thrackles.py),
      with the rotation system of the thrackle: the crossing patterns of random thrackles, on
      which every statement must be true, and these patterns changed in one to three random
      places (a sign, or two neighbours in an order) as in literal_check.py.

usage:  python3 tests/constraint_check.py [-j WORKERS] [quick]
    (no argument)  6 random patterns per instance; 2 thrackles per graph, each also changed 5 times:
                   12 minutes with 6 workers
    quick          every 10th instance and every 10th graph only
Needs the package python-sat and tests/engine/engine_sample.  Recorded output: data/constraint_check.txt.
"""
import hashlib, itertools, random, subprocess, sys, time
from multiprocessing import Pool
from common import ENGINE_SAMPLE, need
from thrackle import graphs, boolexpr
from thrackle.conditions import orders_and_cuts, triangles
from thrackle.formula import dimacs
from formulas import recorded
import literal_check as lit
import random_thrackles as rt

SEED = 20261127
KINDS = ["orders", "(K1)", "(K1), all legs of a vertex", "(K2)", "(T)", "expression against clauses"]
RANDOM, THRACKLES, CHANGES = 6, 2, 5
SHOWN = 3                           # disagreements printed in full per instance


# ----------------------------------------------------------------------------------------------
# Truth values of the expressions of thrackle/boolexpr.py
# ----------------------------------------------------------------------------------------------
def program(roots):
    """The sub-expressions of the given expressions, each once, in the order in which they were
    created; the arguments of an expression were created before it."""
    seen, stack = {}, list(roots)
    while stack:
        x = stack.pop()
        if x.id in seen: continue
        seen[x.id] = x
        if x.op in ("not", "and", "xor"):
            assert all(a.id < x.id for a in x.args)
            stack.extend(x.args)
        else:
            assert x.op in ("var", "const")
    return [(i, seen[i].op, [a.id for a in seen[i].args] if seen[i].op in ("not", "and", "xor") else seen[i].args)
            for i in sorted(seen)]


def evaluate(prog, val):
    """val: number of an expression -> truth value, given for the variables; filled in for the rest."""
    for i, op, args in prog:
        if op == "var": val[i]                      # KeyError: a variable that is no sign and no order
        elif op == "const": val[i] = args[0]
        elif op == "not": val[i] = not val[args[0]]
        elif op == "and": val[i] = all(val[a] for a in args)
        else: val[i] = val[args[0]] != val[args[1]]
    return val


# ----------------------------------------------------------------------------------------------
# Labels
# ----------------------------------------------------------------------------------------------
def canon(label):
    """one label for the different ways of writing the same statement"""
    if label[0] == "K1":                            # edges at z in cyclic order: smallest first
        es = list(label[3:]); i = es.index(min(es))
        return label[:3] + tuple(es[i:] + es[:i])
    if label[0] == "K2":                            # two paths (vertex, two edges)
        r, z, e1, e2, w, f1, f2 = label[1:]
        return ("K2", r) + tuple(sorted([(z, min(e1, e2), max(e1, e2)), (w, min(f1, f2), max(f1, f2))]))
    if label[0] == "T":                             # (the encoder's labels also name the equation)
        u, e1, e2, r = label[1:5]
        return ("T", u, min(e1, e2), max(e1, e2), r)
    return label


def kind_of(label):
    if label[0] == "K1": return "(K1)" if len(label) == 6 else "(K1), all legs of a vertex"
    return {"K2": "(K2)", "T": "(T)"}[label[0]]


# ----------------------------------------------------------------------------------------------
# The encoder's statements for one instance
# ----------------------------------------------------------------------------------------------
class Encoder:
    def __init__(self, n, edges, rot):
        from pysat.solvers import Solver
        for u in range(n):                          # as in thrackle/formula.py
            at = [i for i, e in enumerate(edges) if u in e]
            assert len(at) <= 2 or (u in rot and sorted(rot[u]) == at), f"no rotation, or a wrong one, at vertex {u}"
        boolexpr.reset()
        lab1, lab2 = [], []
        self.S, self.O, cuts = orders_and_cuts(n, edges, rot, labels=lab1)
        tri = triangles(n, edges, rot, self.S, self.O, labels=lab2)
        assert len(lab1) == len(cuts) and len(lab2) == len(tri)
        assert all(l[0] in ("order", "K1", "K2") for l in lab1) and all(l[0] == "T" for l in lab2)
        m = len(edges)
        indep = lambda e, f: e != f and not (set(edges[e]) & set(edges[f]))
        self.part = [[f for f in range(m) if indep(e, f)] for e in range(m)]
        assert set(self.S) == {(e, f) for e in range(m) for f in self.part[e] if e < f}
        assert set(self.O) == {(e, f, g) for e in range(m) for f, g in itertools.combinations(self.part[e], 2)}
        self.statements = cuts + tri
        self.cuts = [(label, c.id) for label, c in zip(lab1, cuts)]
        self.prog = program(cuts)
        # the same expressions as clauses: one literal for each statement, nothing asserted
        cnf = boolexpr.CNF()
        self.lits = [cnf.lit(c) for c in cuts]
        self.inputs = [(x.id, cnf.lit(x)) for x in list(self.S.values()) + list(self.O.values())]
        self.clauses = Solver(name="minisat22", bootstrap_with=cnf.clauses)
        # the statements of each triangle as clauses, with the sign and order variables that occur in them
        unknown = {x.id for x in self.S.values()} | {x.id for x in self.O.values()}
        groups = {}
        for label, c in zip(lab2, tri):
            groups.setdefault(label[:5], []).append(c)
        self.tri = []
        for label, cs in groups.items():
            cnf = boolexpr.CNF()
            for c in cs: cnf.assert_true(c)
            fixed = [(i, v) for i, v in cnf.var.items() if i in unknown]
            self.tri.append((label, Solver(name="cadical153", bootstrap_with=cnf.clauses), fixed))

    def verdicts(self, sign, pos):
        """label -> the encoder's verdicts under the pattern (one, unless a label occurs twice); the
        truth values of the order statements; the statements whose clauses give another value"""
        val = {x.id: sign[k] == 1 for k, x in self.S.items()}
        val.update((x.id, pos[e][f] < pos[e][g]) for (e, f, g), x in self.O.items())
        evaluate(self.prog, val)
        assert self.clauses.solve(assumptions=[v if val[i] else -v for i, v in self.inputs])
        model = self.clauses.get_model()
        out, order, other = {}, [], []
        for (label, i), l in zip(self.cuts, self.lits):
            if (model[abs(l) - 1] == l) != val[i]: other.append(label)
            if label[0] == "order": order.append((label, val[i]))
            else: out.setdefault(canon(label), []).append(val[i])
        for label, solver, fixed in self.tri:
            out.setdefault(canon(label), []).append(solver.solve(assumptions=[v if val[i] else -v for i, v in fixed]))
        return out, order, other

    def digest(self):
        """SHA-256 of the formula made of these statements as in thrackle/formula.py"""
        cnf = boolexpr.CNF()
        for c in self.statements: cnf.assert_true(c)
        return hashlib.sha256(dimacs(cnf).encode()).hexdigest()

    def close(self):
        self.clauses.delete()
        for _, solver, _ in self.tri: solver.delete()


def printed_verdicts(P):
    """label -> the verdicts of literal_check.py"""
    out = {}
    for r in range(P.m):
        for label, ok in lit.cut_parts(P, r, triples=True):
            out.setdefault(canon(label), []).append(ok)
    for tau in lit.triangles_of(P):
        out.setdefault(canon(("T",) + tau), []).append(lit.triangle_ok(P, *tau))
    return out


class Tally:
    def __init__(self):
        self.n = {k: [0, 0, 0, 0] for k in KINDS}   # compared, true, false, disagreements
        self.labels = 0                             # labels that do not correspond
        self.patterns = 0
        self.notes = []

    def add(self, other):
        for k in KINDS:
            self.n[k] = [a + b for a, b in zip(self.n[k], other.n[k])]
        self.labels += other.labels; self.patterns += other.patterns; self.notes += other.notes

    def bad(self):
        return self.labels + sum(v[3] for v in self.n.values())


def compare(enc, where, n, edges, rot, sign, orders, tally):
    """all statements of one instance under one pattern"""
    P = lit.Pattern(n, edges, rot, sign, orders)
    E, order, other = enc.verdicts(sign, P.pos)
    L = printed_verdicts(P)
    at_vertex = {}                                  # the encoder's (K1) triples at (r, z)
    for label, v in E.items():
        if label[0] == "K1": at_vertex.setdefault(label[1:3], []).extend(v)
    notes = [f"{label}: the clauses give another truth value than the expression" for label in other]
    t = tally.n["expression against clauses"]
    t[0] += len(enc.cuts); t[1] += sum(val for _, val in order) + sum(v for l, vs in E.items() if l[0] != "T" for v in vs)
    t[3] += len(other); t[2] = t[0] - t[1]
    for label, v in order:                          # the printed condition: a linear order, so true
        t = tally.n["orders"]; t[0] += 1; t[1] += v; t[2] += not v; t[3] += not v
        if not v: notes.append(f"{label}: encoder False, but the order is linear")
    for label in sorted(set(E) | set(L), key=str):
        kind = kind_of(label)
        if kind == "(K1), all legs of a vertex":
            trios = {canon(label[:3] + c) for c in itertools.combinations(label[3:], 3)}
            mine = [l for l in E if l[0] == "K1" and l[1:3] == label[1:3]]
            e = [all(at_vertex.get(label[1:3], []))] if label in L and set(mine) == trios else []
        else:
            e = E.get(label, [])
        l = L.get(label, [])
        if len(e) != 1 or len(l) != 1:
            tally.labels += 1
            notes.append(f"{label}: produced {len(e)} times by the encoder and {len(l)} times by literal_check.py")
            continue
        t = tally.n[kind]; t[0] += 1; t[1] += l[0]; t[2] += not l[0]; t[3] += e[0] != l[0]
        if e[0] != l[0]: notes.append(f"{label}: encoder {e[0]}, printed condition {l[0]}")
    tally.patterns += 1
    if notes:
        tally.notes.append(f"  DISAGREEMENT {where}: {len(notes)} statements, the first ones: " + "; ".join(notes[:SHOWN])
                           + f"\n    n={n} edges={edges} rot={rot}\n    sign={sign}\n    orders={orders}")
        del tally.notes[SHOWN:]
    return not notes and all(v[0] for v in L.values())      # agreement, and every statement true


# ----------------------------------------------------------------------------------------------
# (a) random patterns on the instances of the theorem
# ----------------------------------------------------------------------------------------------
def job_a(job):
    tag, n, edges, rot, count = job
    edges = [tuple(e) for e in edges]
    rng = random.Random(f"{SEED} {tag}")
    enc = Encoder(n, edges, rot)
    tally = Tally()
    for i in range(count):
        sign = {k: rng.choice((1, -1)) for k in sorted(enc.S)}
        orders = [rng.sample(p, len(p)) for p in enc.part]
        compare(enc, f"{tag}, random pattern {i}", n, edges, rot, sign, orders, tally)
    same = enc.digest() == recorded().get(f"n{n}/{tag}.cnf")
    enc.close()
    return "a", f"n{n}/{tag}", tally, same


# ----------------------------------------------------------------------------------------------
# (b) thrackles of the graphs with one edge deleted, and changed thrackles
# ----------------------------------------------------------------------------------------------
def job_b(job):
    kind, args, d, count, changes = job
    n, edges, _ = graphs.BUILDERS[kind](*args)
    edges = [tuple(e) for e in edges]
    rest = rt.ordered(n, edges[:d] + edges[d + 1:])
    name = f"n{n}/{kind}_{'_'.join(map(str, args))} minus edge {d} {edges[d]}"
    rng = random.Random(f"{SEED} {name}")
    res = subprocess.run([ENGINE_SAMPLE, "1", str(count), "20000000"] + [str(x) for uv in rest for x in uv],
                         capture_output=True, text=True)
    if res.returncode not in (0, 1): sys.exit(f"{ENGINE_SAMPLE} failed: {res.stderr[:300]}")
    exact, changed, encoders = Tally(), Tally(), {}
    all_true = 0
    for i, line in enumerate(res.stdout.splitlines()):
        orders, sg, rot = rt.parse(line, len(rest))
        key = tuple(sorted((u, tuple(l)) for u, l in rot.items()))
        if key not in encoders: encoders[key] = Encoder(n, rest, rot)
        enc = encoders[key]
        sign = {k: sg[k] for k in sorted(enc.S)}
        all_true += compare(enc, f"{name}, thrackle {i}", n, rest, rot, sign, orders, exact)
        pairs = sorted(sign)
        for j in range(changes):                    # as in `randomised` of literal_check.py
            s = dict(sign); o = [list(x) for x in orders]
            for _ in range(rng.choice((1, 1, 2, 3))):
                if rng.random() < 0.5:
                    pr = rng.choice(pairs); s[pr] = -s[pr]
                else:
                    e = rng.choice([e for e in range(len(rest)) if len(o[e]) >= 2])
                    k = rng.randrange(len(o[e]) - 1)
                    o[e][k], o[e][k + 1] = o[e][k + 1], o[e][k]
            compare(enc, f"{name}, thrackle {i}, change {j}", n, rest, rot, s, o, changed)
    for enc in encoders.values(): enc.close()
    return "b", name, exact, (changed, all_true, len(encoders))


def run(job):
    return job_a(job[1:]) if job[0] == "a" else job_b(job[1:])


def table(title, tally):
    print(title)
    print(f"    {'':28s}{'compared':>12s}{'true':>12s}{'false':>12s}{'disagreements':>15s}")
    for k in KINDS:
        c, t, f, d = tally.n[k]
        print(f"    {k:28s}{c:12,d}{t:12,d}{f:12,d}{d:15,d}")
    print(f"    labels that only one of the two programs has, or has twice: {tally.labels}")


if __name__ == "__main__":
    argv = sys.argv[1:]
    workers = 1
    if argv[:1] == ["-j"]: workers = int(argv[1]); argv = argv[2:]
    step = 10 if "quick" in argv else 1
    need(ENGINE_SAMPLE)
    t0 = time.time()
    jobs = [("a", tag, n, edges, rot, RANDOM) for N in range(5, 15) for tag, n, edges, rot in graphs.instances(N)][::step]
    n_a = len(jobs)
    for N in (13, 14):
        for kind, args in graphs.cases(N):
            n, edges, _ = graphs.BUILDERS[kind](*args)
            jobs += [("b", kind, args, d, THRACKLES, CHANGES) for d in rt.deletions(n, [tuple(e) for e in edges])]
    jobs = jobs[:n_a] + jobs[n_a:][::step]
    total = {"a": Tally(), "b": Tally(), "c": Tally()}
    thrackles = thrackles_true = rotations = certified = 0
    print(f"(a) {n_a} instances of the theorem, {RANDOM} random patterns each;  (b) {len(jobs) - n_a} graphs with one edge "
          f"deleted, {THRACKLES} thrackles each, every thrackle also changed {CHANGES} times")
    print("statements are matched by their labels: (K1) cut edge, vertex, three edges up to cyclic rotation; (K2) cut edge "
          "and two paths (vertex, two edges), in either order of the paths and of the two edges of a path; (T) corner, "
          "its two edges in either order, third edge")
    with Pool(workers) as pool:
        for part, name, tally, more in pool.imap(run, jobs):
            line = "  ".join(f"{k} {tally.n[k][0]}/{tally.n[k][1]}/{tally.n[k][3]}" for k in ("(K1)", "(K2)", "(T)"))
            total[part].add(tally)
            if part == "b":
                changed, all_true, rots = more
                total["c"].add(changed)
                thrackles += tally.patterns; thrackles_true += all_true; rotations += rots
                line += "   changed: " + "  ".join(f"{k} {changed.n[k][0]}/{changed.n[k][1]}/{changed.n[k][3]}" for k in ("(K1)", "(K2)", "(T)"))
                tally.notes += changed.notes
            else:
                certified += more
                line += "   formula " + ("as certified" if more else "NOT THE CERTIFIED ONE")
            bad = tally.bad() + (more[0].bad() if part == "b" else 0)
            print(f"({part}) {name}: {line}   {'ok' if not bad else 'DISAGREEMENT'}", flush=True)
            for note in tally.notes: print(note, flush=True)
    print("\nin the lines above: compared/true/disagreements; true and false are the verdicts of the printed conditions")
    table(f"(a) the {n_a} instances of the theorem, {total['a'].patterns} random patterns", total["a"])
    print(f"    formulas made of the statements that were compared: {certified} of {n_a} identical to the certified ones")
    table(f"(b) {len(jobs) - n_a} graphs with one edge deleted, {rotations} instances (graph, rotation system): "
          f"the patterns of {thrackles} thrackles", total["b"])
    print(f"    thrackles on which every statement is true for both programs: {thrackles_true} of {thrackles}")
    table(f"(b) the same instances: {total['c'].patterns} patterns of thrackles changed in one to three places", total["c"])
    bad = sum(t.bad() for t in total.values())
    wrong = thrackles - thrackles_true
    print(f"time {time.time() - t0:.0f}s")
    if certified < n_a: print(f"{n_a - certified} formulas are not the certified ones")
    if wrong: print(f"{wrong} thrackles violate a statement")
    print("RESULT:", "no disagreement between thrackle/conditions.py and the printed conditions" if not bad
          else f"DISAGREEMENT FOUND ({bad} statements)")
    sys.exit(1 if bad or wrong or not thrackles or certified < n_a else 0)
