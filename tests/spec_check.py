#!/usr/bin/env python3
"""Does the Lean statement of conditions (K) and (T) say what the paper says?

lean/formula/ThrackleFormula/Spec.lean states the two conditions for an abstract pattern
(`Satisfies`), and Theorem.lean proves that a pattern which satisfies them gives a solution of the
formula.  If `Satisfies` asked for more than the paper does, that theorem would say nothing about
thrackles.  Here the statement is evaluated on data by the Lean program lean/formula/SpecCheck.lean
(`speccheck`), which builds a `Pattern` of Spec.lean from signs and orders and evaluates every
instance of (K1), (K2) and (T) with the definitions of Spec.lean, and its verdicts are compared
with the direct implementation of the printed conditions in tests/literal_check.py.

  (a) small graphs that have thrackles (the graphs of literal_check.py and the 27 graphs of
      common.py, every rotation system): every pattern that satisfies (T) and (K), that is, every
      solution of the formula, for the graphs with at most 8 vertices; the first LIMIT solutions
      that the solver finds for the larger ones.  Every instance must be true in Lean.
  (b) the 13- and 14-vertex graphs of the theorem with one edge deleted (the graphs of
      random_thrackles.py): crossing patterns of random thrackles from tests/engine/engine_sample.
      Every instance must be true in Lean.
  (c) negative controls: patterns of (a), and the thrackles of (b), changed in one to three random
      places (a sign, or two neighbours in an order), as in literal_check.py.  For every cut edge
      r, "all instances of (K1) and (K2) for r are true in Lean" must equal `cut_ok` of
      literal_check.py, and for the whole pattern the same is compared for (K1) and for (K2)
      separately; for every triangle that `triangle_ok` finds satisfiable, Lean must confirm the
      colouring.  A triangle without a colouring cannot be checked by evaluation and is only
      counted.
  (d) tests of this test, on the first VARIANTS patterns of each graph of (a): the pattern with one
      convention changed (all signs reversed, all orders reversed, all rotations reversed, one edge
      redirected), compared as in (c); if Lean and literal_check.py read the data in the same
      way, they agree on these too, and most of them are rejected.  And the true pattern with one
      colour changed in the colouring of every triangle: Lean must reject each of these colourings.

speccheck gives two answers for a pattern.  It counts the instances of (K1), (K2), (T) and those
that fail; and it evaluates functions that only answer yes or no, for which SpecCheck.lean proves
that "yes" implies `Satisfies` (`satisfies_of_allOk`), for the whole pattern and for (K1), (K2) of
each cut edge.  The two answers must agree, and for the patterns of (a) and (b) the answer must be
"yes".

(T) asks for colours.  `triangle_ok` only decides whether there are any; `colouring` below finds
them (the equations along each edge, then a search through the points), and they are written to
the file for Lean.  A wrong colouring could only make Lean report a failure, never hide one.

Lean's numbers of instances are multiples of the numbers of statements of literal_check.py, because
in Lean a statement occurs once for every way of naming it.  The numbers are compared too:
  (K2)  8 instances for two paths (the paths in either order, the two edges of each in either order);
  (K1)  (d + 1) * C(d, 3) instances for a vertex with d legs: every three of them, read from each of
        the d starting points of the rotation, and the first starting point twice (k = 0 and k = d);
  (T)   every triangle twice, as (u; e1, e2; r) and (u; e2, e1; r), and for an edge with k coloured
        points C(k, 2) instances, one for every two of them (triangle_ok only uses neighbours).

usage:  python3 tests/spec_check.py [-j WORKERS] [quick] [a] [b]
    (c) is run with (a) and with (b), (d) with (a); the default is 3 workers
    (no argument)  everything: 10 minutes with 3 workers
    quick          every 8th graph of (a) and every 16th of (b): 3 minutes
Needs python-sat, tests/engine/engine_sample and lean/formula/.lake/build/bin/speccheck
(`cd lean/formula && lake build speccheck`).  Recorded output: data/spec_check.txt.
"""
import collections, math, os, random, subprocess, sys, tempfile, time
from multiprocessing import Pool
from common import ENGINE_SAMPLE, TEST_GRAPHS, need, rotation_systems, solutions, vertices
from thrackle import graphs
import literal_check as lit
import random_thrackles as rt

HERE = os.path.dirname(os.path.abspath(__file__))
SPECCHECK = os.environ.get("SPECCHECK") or os.path.join(os.path.dirname(HERE), "lean", "formula", ".lake", "build", "bin",
                                                        "speccheck")
SEED = 20261127
ALL_UP_TO = 8          # (a): every solution for graphs with at most this many vertices ...
CAP = 5500             #      ... unless a rotation system has more than this many
LIMIT = 200            # (a): number of solutions taken for the other graphs
CHANGES = 60           # (c): changed patterns per graph and rotation system
VARIANTS = 25          # (d): patterns per graph and rotation system
STEP_B, THRACKLES = 2, 2   # (b): every second graph of the list, two thrackles each
CHANGES_B = 2          # (c): changed patterns per thrackle of (b)
SHOWN = 3


# ----------------------------------------------------------------------------------------------
# Colours for a triangle
# ----------------------------------------------------------------------------------------------
def colours(P, u, e1, e2, r):
    """Colours as condition (T) asks for them for the triangle (u; e1, e2; r), or None if there are
    none: point -> 0 or 1, for the points that occur in an equation; a point is ("v", vertex) or
    ("x", a, b) for the crossing of the edges a < b.  Coloured points are the vertices other than
    u and the crossings of two edges of which neither is e1, e2 or r, as in Section 2 of the paper."""
    side = (e1, e2, r)
    pos = P.pos

    def meets(e, s):                    # e meets the side s on the triangle (Definition 2.2)
        if s == r:                      # on r: between its crossings with e1 and e2
            a, b = pos[r][e1], pos[r][e2]
            return min(a, b) < pos[r][e] < max(a, b)
        if P.edges[s][0] == u:          # on e1 or e2: between u and the crossing with r
            return pos[s][e] < pos[s][r]
        return pos[s][r] < pos[s][e]

    links = {}                          # point -> [(next coloured point of an edge, do the colours differ)]
    for e in range(P.m):
        if e in side: continue
        tail, head = P.edges[e]
        last, d = (("v", tail) if tail != u else None), 0
        stops = [("x", min(e, f), max(e, f)) if f not in side else f for f in P.orders[e]]
        if head != u: stops.append(("v", head))
        for p in stops:
            if not isinstance(p, tuple):            # a side of the triangle
                d ^= int(meets(e, p))
                continue
            if last is not None:
                links.setdefault(last, []).append((p, d))
                links.setdefault(p, []).append((last, d))
            last, d = p, 0
    colour = {}
    for start in links:
        if start in colour: continue
        colour[start] = 0
        stack = [start]
        while stack:
            p = stack.pop()
            for q, d in links[p]:
                if q not in colour:
                    colour[q] = colour[p] ^ d
                    stack.append(q)
                elif colour[q] != colour[p] ^ d:
                    return None
    return colour


def as_lists(colour):
    """the vertices with colour 1 and the crossings with colour 1 (every other point has colour 0)"""
    return (sorted(p[1] for p, c in colour.items() if c and p[0] == "v"),
            sorted(p[1:] for p, c in colour.items() if c and p[0] == "x"))


def colouring(P, u, e1, e2, r):
    colour = colours(P, u, e1, e2, r)
    return None if colour is None else as_lists(colour)


# ----------------------------------------------------------------------------------------------
# One pattern: what literal_check.py says, and the records for Lean
# ----------------------------------------------------------------------------------------------
def printed_verdicts(P):
    """(K) for every cut edge, the number of triangles, the satisfiable triangles with colours, the
    numbers of instances of (K1), (K2), (T) that Lean should find (see the head of the file), and
    (K1) and (K2) separately: are all statements of that kind true"""
    cut, k1, k2, t, kinds = [], 0, 0, 0, {"K1": True, "K2": True}
    for r in range(P.m):
        parts = list(lit.cut_parts(P, r))
        cut.append(all(ok for _, ok in parts))
        for label, ok in parts:
            kinds[label[0]] &= ok
            if label[0] == "K1":
                d = len(label) - 3                      # the legs at the vertex
                k1 += (d + 1) * math.comb(d, 3)
            else:
                k2 += 8
    triangles, coloured = 0, []
    for tau in lit.triangles_of(P):
        triangles += 1
        ok = lit.triangle_ok(P, *tau)
        col = colouring(P, *tau)
        assert (col is not None) == ok, f"colouring() and triangle_ok disagree on the triangle {tau}"
        if ok:
            coloured.append((tau, col))
            u, sides = tau[0], tau[1:]
            for e in range(P.m):
                if e in sides: continue
                k = (P.edges[e][0] != u) + (P.edges[e][1] != u) + sum(f not in sides for f in P.orders[e])
                t += 2 * math.comb(k, 2)
    return cut, triangles, coloured, (k1, k2, t), kinds


def records(ident, P, coloured):
    """the pattern in the format of speccheck (see lean/formula/SpecCheck.lean)"""
    lines = [f"pattern {ident}", f"n {P.n}", "edges " + " ".join(f"{a} {b}" for a, b in P.edges)]
    lines += [f"rot {v} " + " ".join(map(str, lst)) for v, lst in sorted(P.rot.items())]
    # sign[(e, f)] for independent e < f: sgn(e, f), +1 if e crosses f from the left of f to its right
    lines.append("signs " + " ".join(f"{e} {f} {1 if s == 1 else 0}" for (e, f), s in sorted(P.sign.items())))
    # orders[e]: the edges that cross e, in the order in which e meets them from its tail to its head
    lines += [f"order {e} " + " ".join(map(str, o)) for e, o in enumerate(P.orders)]
    for (u, e1, e2, r), (vs, xs) in coloured:
        lines.append(f"tri {u} {e1} {e2} {r} {len(vs)} " + " ".join(map(str, vs)) + " "
                     + " ".join(f"{a} {b}" for a, b in xs))
    lines.append("end")
    return "\n".join(lines) + "\n"


def run_lean(text):
    """ident -> {"K1": [instances, true, false], "K2": .., "Kr": failures per cut edge, "TRI": [triangles,
    with a colouring, confirmed], "T": .., "PROVED": [whole pattern, cut edge 0, ...]}; ident -> FAIL lines"""
    with tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False) as f:
        f.write(text)
    try:
        res = subprocess.run(["nice", "-n", "5", SPECCHECK, f.name], capture_output=True, text=True)
    finally:
        os.unlink(f.name)
    out, fails, errors = {}, collections.defaultdict(list), []
    for line in res.stdout.splitlines():
        head, _, rest = line.partition(" | ")
        kind, _, ident = head.partition(" ")
        if kind == "RESULT":
            parts = [p.split() for p in rest.split(" | ")]
            assert [p[0] for p in parts] == ["K1", "K2", "Kr", "TRI", "T", "PROVED"], line
            out[int(ident)] = {p[0]: [int(x) for x in p[1:]] for p in parts}
        elif kind == "FAIL": fails[int(ident)].append(rest)
        elif kind == "ERROR": errors.append(line)
        elif kind != "DONE": errors.append("not understood: " + line)
    if res.returncode != 0 or res.stderr.strip():
        errors.append(f"speccheck: exit code {res.returncode}, {res.stderr.strip()[:300]}")
    return out, fails, errors


def change(rng, sign, orders):
    """the pattern changed in one to three random places, as in `randomised` of literal_check.py"""
    s = dict(sign); o = [list(x) for x in orders]
    pairs = sorted(s)
    for _ in range(rng.choice((1, 1, 2, 3))):
        if rng.random() < 0.5:
            pr = rng.choice(pairs); s[pr] = -s[pr]
        else:
            e = rng.choice([e for e in range(len(o)) if len(o[e]) >= 2])
            i = rng.randrange(len(o[e]) - 1)
            o[e][i], o[e][i + 1] = o[e][i + 1], o[e][i]
    return s, o


def check(where, patterns, thrackles):
    """patterns: [(description, Pattern)].  Runs Lean on all of them and compares.  thrackles: every
    instance must be true.  Returns the numbers and the descriptions of whatever is wrong."""
    tally, notes = collections.Counter(), []
    expected = [printed_verdicts(P) for _, P in patterns]
    text = "".join(records(i, P, expected[i][2]) for i, (_, P) in enumerate(patterns))
    lean, fails, errors = run_lean(text)
    notes += [f"  ERROR {where}: {e}" for e in errors]
    tally["wrong"] += len(errors)
    for i, (what, P) in enumerate(patterns):
        cut, triangles, coloured, numbers, kinds = expected[i]
        if i not in lean:
            notes.append(f"  ERROR {where}, {what}: no result from Lean"); tally["wrong"] += 1
            continue
        k1, k2, kr, tri, t, proved = (lean[i][k] for k in ("K1", "K2", "Kr", "TRI", "T", "PROVED"))
        bad = []
        tally["patterns"] += 1
        for name, v in (("K1", k1), ("K2", k2), ("T", t)):
            tally[name] += v[0]; tally[name + " true"] += v[1]; tally[name + " false"] += v[2]
        tally["T odd"] += t[3]
        tally["triangles in Lean"] += tri[0]; tally["with a colouring"] += tri[1]; tally["confirmed"] += tri[2]
        tally["triangles without colours"] += triangles - len(coloured)
        tally["satisfied by Python"] += all(cut) and len(coloured) == triangles
        if (k1[0], k2[0], t[0]) != numbers:
            bad.append(f"numbers of instances (K1), (K2), (T): Lean {(k1[0], k2[0], t[0])}, expected {numbers}")
        # (K): cut edge by cut edge, and as a whole
        if len(kr) != P.m: bad.append(f"Lean has {len(kr)} cut edges, the graph {P.m} edges")
        for r, (f, ok) in enumerate(zip(kr, cut)):
            same = (f == 0) == ok
            tally["cut edges"] += 1; tally["cut edges true"] += ok; tally["cut edges, different verdict"] += not same
            if not same: bad.append(f"(K) for the cut edge {r}: {f} failing instances in Lean, cut_ok says {ok}")
        whole = (k1[2] + k2[2] == 0) == all(cut)
        tally["(K) true"] += all(cut); tally["(K), different verdict"] += not whole
        if not whole: bad.append(f"(K): {k1[2] + k2[2]} failing instances in Lean, printed_K says {all(cut)}")
        for name, v in (("K1", k1), ("K2", k2)):        # the two parts of (K) separately
            same = (v[2] == 0) == kinds[name]
            tally[f"({name}) true"] += kinds[name]; tally[f"({name}), different verdict"] += not same
            if not same: bad.append(f"({name}): {v[2]} failing instances in Lean, all statements true for literal_check.py: {kinds[name]}")
        # (T): Lean has every triangle twice (e1 and e2 in either order)
        if tri[0] != 2 * triangles: bad.append(f"{tri[0]} triangles in Lean, {triangles} in literal_check.py (expected twice as many)")
        if tri[1] != 2 * len(coloured): bad.append(f"Lean used {tri[1]} colourings, {len(coloured)} were written (expected twice as many)")
        if tri[2] != tri[1] or t[2]:
            bad.append(f"(T): Lean rejects the colouring of {tri[1] - tri[2]} triangles that triangle_ok finds satisfiable ({t[2]} failing instances)")
        # the answers of the functions for which the ranges are proved to suffice
        counted = k1[2] + k2[2] + t[2] == 0 and tri[1] == tri[0]
        tally["proved yes"] += proved[0]
        if proved[0] != counted or proved[1:] != [int(f == 0) for f in kr]:
            bad.append(f"the proved functions answer {proved}, the counts say {int(counted)} and {[int(f == 0) for f in kr]}")
        if thrackles and not proved[0]:
            bad.append("the proved function does not answer yes for a pattern that should satisfy everything")
        if thrackles and (k1[2] or k2[2] or t[2] or not all(cut) or len(coloured) != triangles):
            bad.append(f"a pattern that should satisfy everything does not: Lean (K1) {k1[2]}, (K2) {k2[2]}, (T) {t[2]} failing instances; "
                       f"literal_check.py: (K) {all(cut)}, triangles satisfiable {len(coloured)} of {triangles}")
        if bad:
            tally["wrong"] += 1
            notes.append(f"  DISAGREEMENT {where}, {what}: " + "; ".join(bad[:SHOWN]) + "".join(f"\n    Lean: {l}" for l in fails[i])
                         + f"\n    n={P.n} edges={P.edges} rot={P.rot}\n    sign={P.sign}\n    orders={P.orders}")
    return tally, notes[:SHOWN]


def check_spoiled(where, patterns):
    """(d): in the colouring of every triangle one colour is changed, at a point that occurs in an
    equation.  Lean must reject every such colouring (and still confirm the colourings of the
    triangles without equations)."""
    tally, notes, text, want = collections.Counter(), [], "", []
    for i, (_, P) in enumerate(patterns):
        cols, spoiled = [], 0
        for tau in lit.triangles_of(P):
            colour = colours(P, *tau)
            assert colour is not None
            if colour:
                colour[min(colour)] ^= 1; spoiled += 1
            cols.append((tau, as_lists(colour)))
        text += records(i, P, cols); want.append((len(cols), spoiled))
    lean, _, errors = run_lean(text)
    notes += [f"  ERROR {where}: {e}" for e in errors]
    tally["wrong"] += len(errors)
    for i, (what, P) in enumerate(patterns):
        triangles, spoiled = want[i]
        tri, proved = (lean[i]["TRI"], lean[i]["PROVED"]) if i in lean else ([0, 0, 0], [1])
        tally["patterns"] += 1; tally["triangles"] += triangles; tally["colourings changed"] += spoiled
        tally["rejected by Lean"] += (tri[1] - tri[2]) // 2
        if tri[0] != 2 * triangles or tri[1] != tri[0] or tri[1] - tri[2] != 2 * spoiled or (spoiled and proved[0]):
            tally["wrong"] += 1
            notes.append(f"  WRONG {where}, {what}, one colour changed in {spoiled} of {triangles} colourings: Lean's triangles {tri}, proved {proved[0]}")
    return tally, notes[:SHOWN]


def variants(n, edges, rot, s, o):
    """(d): the pattern with one convention changed"""
    yield "all signs reversed", lit.Pattern(n, edges, rot, {k: -v for k, v in s.items()}, o)
    yield "all orders reversed", lit.Pattern(n, edges, rot, s, [x[::-1] for x in o])
    if rot: yield "all rotations reversed", lit.Pattern(n, edges, {v: l[::-1] for v, l in rot.items()}, s, o)
    yield "edge 0 redirected", lit.Pattern(n, [edges[0][::-1]] + edges[1:], rot, s, o)


# ----------------------------------------------------------------------------------------------
# (a), (c) and (d): small graphs
# ----------------------------------------------------------------------------------------------
def small_instances():
    seen, out = set(), []

    def add(name, n, edges, rot):
        edges = [tuple(e) for e in edges]
        rot = lit.prune(n, edges, rot)
        key = (n, tuple(edges), tuple(sorted((v, tuple(l)) for v, l in rot.items())))
        if key not in seen:
            seen.add(key); out.append((name, n, edges, rot))

    for name, (n, edges, rots) in list(lit.small_graphs()) + list(lit.larger_graphs()):
        for i, rot in enumerate(rots):
            add(name + (f", rotation {i}" if len(rots) > 1 else ""), n, edges, rot)
    for name, edges in TEST_GRAPHS:
        n = vertices(edges)
        rots = list(rotation_systems(n, edges))
        for i, rot in enumerate(rots):
            add(name + " (common.py)" + (f", rotation {i}" if len(rots) > 1 else ""), n, edges, rot)
    return out


def job_small(job):
    name, n, edges, rot = job
    t0 = time.time()
    if n <= ALL_UP_TO:
        sols = solutions(n, edges, rot, limit=CAP + 1)
        complete = len(sols) <= CAP
        if not complete: sols = sols[:LIMIT]
    else:
        sols = solutions(n, edges, rot, limit=LIMIT)
        complete = len(sols) < LIMIT
    exact, notes = check(name, [(f"solution {i}", lit.Pattern(n, edges, rot, s, o)) for i, (s, o) in enumerate(sols)], True)
    changed = collections.Counter()
    if sols:
        rng = random.Random(f"{SEED} {name}")
        pats = []
        for j in range(CHANGES):
            s, o = change(rng, *rng.choice(sols))
            pats.append((f"changed pattern {j}", lit.Pattern(n, edges, rot, s, o)))
        changed, more = check(name, pats, False)
        notes += more
    extra = {}
    if sols:                                            # (d)
        first = sols[:VARIANTS]
        kinds = {}
        for i, (s, o) in enumerate(first):
            for kind, Q in variants(n, edges, rot, s, o):
                kinds.setdefault(kind, []).append((f"solution {i}, {kind}", Q))
        for kind, pats in kinds.items():
            extra[kind], more = check(name, pats, False)
            notes += more
        extra["one colour changed"], more = check_spoiled(name, [(f"solution {i}", lit.Pattern(n, edges, rot, s, o))
                                                                 for i, (s, o) in enumerate(first)])
        notes += more
    return "a", name, exact, changed, extra, notes, f"{'all' if complete else 'the first'} {len(sols)} solutions", time.time() - t0


# ----------------------------------------------------------------------------------------------
# (b): thrackles of the graphs of the theorem with one edge deleted
# ----------------------------------------------------------------------------------------------
def job_big(job):
    kind, args, d = job
    t0 = time.time()
    n, edges, _ = graphs.BUILDERS[kind](*args)
    edges = [tuple(e) for e in edges]
    rest = rt.ordered(n, edges[:d] + edges[d + 1:])
    m = len(rest)
    name = f"n{n}/{kind}_{'_'.join(map(str, args))} minus edge {d} {edges[d]}"
    res = subprocess.run([ENGINE_SAMPLE, "1", str(THRACKLES), "20000000"] + [str(x) for uv in rest for x in uv],
                         capture_output=True, text=True)
    if res.returncode not in (0, 1): sys.exit(f"{ENGINE_SAMPLE} failed: {res.stderr[:300]}")
    indep = lambda e, f: not (set(rest[e]) & set(rest[f]))
    pats = []
    for i, line in enumerate(res.stdout.splitlines()):
        orders, sg, rot = rt.parse(line, m)
        for u in range(n):                              # as thrackle/formula.py asks
            at = [k for k, e in enumerate(rest) if u in e]
            assert len(at) <= 2 or (u in rot and sorted(rot[u]) == at), f"no rotation, or a wrong one, at vertex {u}"
        sign = {(e, f): sg[(e, f)] for e in range(m) for f in range(e + 1, m) if indep(e, f)}
        pats.append((f"thrackle {i}", lit.Pattern(n, rest, rot, sign, orders)))
    exact, notes = check(name, pats, True)
    rng = random.Random(f"{SEED} {name}")
    pats2 = []
    for i, (_, P) in enumerate(pats):
        for j in range(CHANGES_B):
            s, o = change(rng, P.sign, P.orders)
            pats2.append((f"thrackle {i}, change {j}", lit.Pattern(n, rest, P.rot, s, o)))
    changed, more = check(name, pats2, False)
    return "b", name, exact, changed, {}, notes + more, f"{len(pats)} thrackles", time.time() - t0


def run(job):
    return job_small(job[1:]) if job[0] == "a" else job_big(job[1:])


def table(title, t):
    print(title)
    print(f"    patterns {t['patterns']:,}; satisfying (T) and (K) according to literal_check.py: {t['satisfied by Python']:,}; "
          f"`allOk` true in Lean, which implies `Satisfies`: {t['proved yes']:,}")
    print(f"    {'':8s}{'instances in Lean':>20s}{'true':>16s}{'false':>14s}")
    for k in ("K1", "K2", "T"):
        print(f"    ({k}){'':{6 - len(k)}s}{t[k]:20,d}{t[k + ' true']:16,d}{t[k + ' false']:14,d}")
    print(f"    instances of (T) in which the colours must differ (an odd number of sides between the two points): {t['T odd']:,}")
    print(f"    (K) cut edge by cut edge: {t['cut edges']:,} compared, true for literal_check.py {t['cut edges true']:,}, "
          f"different verdict in Lean {t['cut edges, different verdict']:,}")
    print(f"    (K) as a whole: true for literal_check.py {t['(K) true']:,} of {t['patterns']:,}, different verdict in Lean {t['(K), different verdict']:,}")
    for k in ("K1", "K2"):
        print(f"    ({k}) alone: every statement true for literal_check.py in {t[f'({k}) true']:,} of {t['patterns']:,} patterns, "
              f"different verdict in Lean {t[f'({k}), different verdict']:,}")
    print(f"    (T): triangles in Lean {t['triangles in Lean']:,} (each twice), with a colouring from Python {t['with a colouring']:,}, "
          f"colouring confirmed by Lean {t['confirmed']:,}; triangles that triangle_ok finds unsatisfiable (not checked in Lean) "
          f"{t['triangles without colours']:,}")
    print(f"    patterns with something wrong: {t['wrong']}")


if __name__ == "__main__":
    argv = sys.argv[1:]
    workers = 3
    if argv[:1] == ["-j"]: workers = int(argv[1]); argv = argv[2:]
    quick = "quick" in argv
    parts = [p for p in argv if p in ("a", "b")] or ["a", "b"]
    need(ENGINE_SAMPLE)
    if not os.path.exists(SPECCHECK): sys.exit(f"missing {SPECCHECK}: build it with\n    cd lean/formula && lake build speccheck")
    t0 = time.time()
    jobs = []
    if "a" in parts:
        jobs += [("a",) + inst for inst in small_instances()][::8 if quick else 1]
    if "b" in parts:
        big = []
        for N in (13, 14):
            for kind, args in graphs.cases(N):
                n, edges, _ = graphs.BUILDERS[kind](*args)
                big += [("b", kind, args, d) for d in rt.deletions(n, [tuple(e) for e in edges])]
        jobs += big[::16 if quick else STEP_B]
    total = {k: collections.Counter() for k in ("a", "b", "a changed", "b changed")}
    control = collections.defaultdict(collections.Counter)
    count = collections.Counter()
    with Pool(workers) as pool:
        for part, name, exact, changed, extra, notes, what, secs in pool.imap(run, jobs):
            total[part] += exact; total[part + " changed"] += changed
            for kind, tally in extra.items(): control[kind] += tally
            count[part] += 1; count[part + " with patterns"] += exact["patterns"] > 0
            line = "  ".join(f"({k}) {exact[k]}/{exact[k + ' true']}/{exact[k + ' false']}" for k in ("K1", "K2", "T"))
            if changed["patterns"]:
                line += f"   {changed['patterns']} changed: " + "  ".join(
                    f"({k}) {changed[k]}/{changed[k + ' true']}/{changed[k + ' false']}" for k in ("K1", "K2", "T"))
            wrong = exact["wrong"] + changed["wrong"] + sum(t["wrong"] for t in extra.values()) + len(notes)
            print(f"({part}) {name}: {what}: {line}   {'ok' if not wrong else 'WRONG'}  [{secs:.0f}s]", flush=True)
            for note in notes: print(note, flush=True)
    print("\nin the lines above: instances in Lean/true/false")
    if "a" in parts:
        table(f"(a) {count['a']} small graphs with rotation systems, {count['a with patterns']} of them with patterns: "
              f"patterns that satisfy (T) and (K)", total["a"])
        table("(c) the same graphs: patterns of (a) changed in one to three places", total["a changed"])
        print(f"(d) tests of the test, on the first {VARIANTS} patterns of each graph of (a)")
        for kind, t in control.items():
            if kind == "one colour changed":
                print(f"    {kind} in the colouring of every triangle with an equation: {t['patterns']:,} patterns, {t['triangles']:,} triangles, "
                      f"{t['colourings changed']:,} colourings changed, rejected by Lean {t['rejected by Lean']:,}; wrong: {t['wrong']}")
            else:
                print(f"    {kind}: {t['patterns']:,} patterns, still satisfying (T) and (K) for literal_check.py {t['satisfied by Python']:,}, "
                      f"`allOk` true in Lean {t['proved yes']:,}; (K) true for literal_check.py {t['(K) true']:,}, different verdict in Lean "
                      f"{t['(K), different verdict']:,}; cut edges with a different verdict {t['cut edges, different verdict']:,} of {t['cut edges']:,}; "
                      f"triangles without colours {t['triangles without colours']:,}, colourings confirmed by Lean {t['confirmed']:,} of "
                      f"{t['with a colouring']:,}; wrong: {t['wrong']}")
    if "b" in parts:
        table(f"(b) {count['b']} graphs of the theorem with one edge deleted: patterns of random thrackles", total["b"])
        table("(c) the same graphs: the thrackles of (b) changed in one to three places", total["b changed"])
    wrong = sum(t["wrong"] for t in total.values()) + sum(t["wrong"] for t in control.values())
    false_on_thrackles = sum(total[p][k + " false"] for p in "ab" for k in ("K1", "K2", "T"))
    empty = any(not total[p]["patterns"] or not total[p + " changed"]["patterns"] for p in parts)
    print(f"time {time.time() - t0:.0f}s")
    yes = all(total[p]["proved yes"] == total[p]["patterns"] for p in "ab")
    print("RESULT:", "every instance of the Lean statement is true on the patterns of (a) and (b), `allOk` is true for each "
          "of them, and Lean and literal_check.py agree on (c) and (d)" if not wrong and not false_on_thrackles and not empty and yes
          else f"SOMETHING IS WRONG ({wrong} patterns, {false_on_thrackles} false instances on patterns that should satisfy everything)")
    sys.exit(1 if wrong or false_on_thrackles or empty or not yes else 0)
