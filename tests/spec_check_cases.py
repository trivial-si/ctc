#!/usr/bin/env python3
"""The Lean statement of (K) and (T) on the 296 cases of the theorem themselves.

tests/spec_check.py tests the statement of lean/formula/ThrackleFormula/Spec.lean on graphs that
have thrackles.  The cases of the theorem have none, so here the comparison is made on arbitrary
patterns: for each of the 296 cases, PATTERNS random abstract patterns (random signs, random
orders), and for every triangle random colours.  For each of them the Lean program `speccheck`
evaluates every instance of (K1), (K2) and (T) with the definitions of Spec.lean, and the numbers
of instances that are false are compared with numbers that are counted here from the conditions as
printed:

  (K)  for every cut edge r, the number of false instances of (K1) and (K2) in Lean must be
           (d + 1) * (false statements of (K1) at a vertex with d legs, one statement for every
                      three legs)  +  8 * (false statements of (K2)),
       the statements being those of `cut_parts` in tests/literal_check.py.  (In Lean a statement
       of (K1) occurs once for each of the d + 1 starting points from which the rotation is read,
       and a statement of (K2) once for each of the 8 ways of naming its two paths.)
  (T)  for the given colours, the number of instances in Lean, the number of false ones, and the
       number of those in which the colours must differ must be twice the numbers counted by
       `t_counts` below, which is written from Condition (T) and Definition 2.2 of the paper (in
       Lean every triangle occurs twice, with e1 and e2 in either order).

Random colours violate about half of the instances of (T), and random patterns about half of the
statements of (K1) and most of (K2).  So this compares the two readings of the conditions where
they say "false" as well as where they say "true", on the graphs of the theorem, which
tests/spec_check.py cannot do.  It is a comparison of counts for each pattern (for (K): for each
cut edge of each pattern), not of every instance separately.

usage:  python3 tests/spec_check_cases.py [-j WORKERS] [quick | selftest]        (default 3 workers)
    (no argument)  all 296 cases, 20 patterns each: 10 minutes with 3 workers
    quick          every 8th case
    selftest       tests of this test, on every 8th case: Lean is given the pattern with all signs
                   reversed, all orders reversed, all rotations reversed, the first edge redirected,
                   or one colour changed; the counts must then differ
Needs lean/formula/.lake/build/bin/speccheck (`cd lean/formula && lake build speccheck`); Python 3
only.  Recorded output: data/spec_check_cases.txt.
"""
import collections, os, random, subprocess, sys, tempfile, time
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
sys.path.insert(0, HERE)
from thrackle import graphs          # noqa: E402
import literal_check as lit          # noqa: E402

SPECCHECK = os.environ.get("SPECCHECK") or os.path.join(os.path.dirname(HERE), "lean", "formula", ".lake", "build", "bin",
                                                        "speccheck")
SEED = 20261127
PATTERNS = 20          # random patterns for each case


def meets(P, u, e1, e2, r, e, s):
    """e meets the side s on the triangle (u; e1, e2; r) (Definition 2.2)"""
    pos = P.pos
    if s == r:                              # e lies between e1 and e2 in the order of r
        a, b = pos[r][e1], pos[r][e2]
        return min(a, b) < pos[r][e] < max(a, b)
    if P.edges[s][0] == u:                  # s = e_i with tail u: e before r in the order of e_i
        return pos[s][e] < pos[s][r]
    return pos[s][r] < pos[s][e]            # s = e_i with head u: e after r


def t_counts(P, u, e1, e2, r, cv, cx):
    """Condition (T) for the triangle (u; e1, e2; r) and the colours cv (the vertices of colour 1)
    and cx (the crossings {a, b}, a < b, of colour 1): the number of pairs p <_e q of coloured
    points, the number of pairs for which the equation is false, and the number of pairs with an
    odd number of sides between them"""
    sides = (e1, e2, r)
    total = false = odd = 0
    for e in range(P.m):
        if e in sides: continue
        tail, head = P.edges[e]
        points = []                         # (place on e, colour): tail, crossings in the order of e, head
        if tail != u: points.append((-1, tail in cv))
        for i, f in enumerate(P.orders[e]):
            if f not in sides: points.append((i, (min(e, f), max(e, f)) in cx))
        if head != u: points.append((len(P.orders[e]), head in cv))
        met = [P.pos[e][s] for s in sides if P.indep(e, s) and meets(P, u, e1, e2, r, e, s)]
        for i in range(len(points)):
            for j in range(i + 1, len(points)):
                number = sum(points[i][0] < place < points[j][0] for place in met)
                total += 1
                odd += number % 2
                false += (points[i][1] != points[j][1]) != (number % 2 == 1)
    return total, false, odd


def k_counts(P):
    """for every cut edge r: the number of instances of (K1) and (K2) that are false in Lean if Lean
    reads the conditions as tests/literal_check.py does; and the totals for (K1) and (K2)"""
    per_cut, k1, k2 = [], 0, 0
    for r in range(P.m):
        a = b = 0
        legs = collections.Counter()        # vertex -> number of legs: the length of its full statement
        parts = list(lit.cut_parts(P, r, triples=True))
        for label, ok in parts:
            if label[0] == "K1": legs[label[2]] = max(legs[label[2]], len(label) - 3)
        for label, ok in parts:
            if label[0] == "K1":
                d = legs[label[2]]
                if d > 3 and len(label) - 3 == d: continue      # the statement for all legs; its triples follow
                if not ok: a += d + 1
            elif not ok:
                b += 8
        per_cut.append(a + b); k1 += a; k2 += b
    return per_cut, k1, k2


def records(ident, P, coloured):
    """the pattern in the format of speccheck (see lean/formula/SpecCheck.lean)"""
    lines = [f"pattern {ident}", f"n {P.n}", "edges " + " ".join(f"{a} {b}" for a, b in P.edges)]
    lines += [f"rot {v} " + " ".join(map(str, lst)) for v, lst in sorted(P.rot.items())]
    lines.append("signs " + " ".join(f"{e} {f} {1 if s == 1 else 0}" for (e, f), s in sorted(P.sign.items())))
    lines += [f"order {e} " + " ".join(map(str, o)) for e, o in enumerate(P.orders)]
    for (u, e1, e2, r), (vs, xs) in coloured:
        lines.append(f"tri {u} {e1} {e2} {r} {len(vs)} " + " ".join(map(str, vs)) + " " + " ".join(f"{a} {b}" for a, b in xs))
    lines.append("end")
    return "\n".join(lines) + "\n"


def sent(P, coloured, mutation):
    """the data for Lean; with a mutation (tests of this test), one convention is changed in them, and
    the counts must then differ from those made here for the unchanged pattern"""
    if mutation == "signs":
        P = lit.Pattern(P.n, P.edges, P.rot, {k: -v for k, v in P.sign.items()}, P.orders)
    elif mutation == "orders":
        P = lit.Pattern(P.n, P.edges, P.rot, P.sign, [o[::-1] for o in P.orders])
    elif mutation == "rotations":
        P = lit.Pattern(P.n, P.edges, {v: l[::-1] for v, l in P.rot.items()}, P.sign, P.orders)
    elif mutation == "direction":
        P = lit.Pattern(P.n, [P.edges[0][::-1]] + P.edges[1:], P.rot, P.sign, P.orders)
    elif mutation == "colour":             # the colour of one vertex is changed in the colours of the first triangle
        (tau, (vs, xs)) = coloured[0]
        v = next(v for v in range(P.n) if v != tau[0])
        coloured = [(tau, (sorted(set(vs) ^ {v}), xs))] + coloured[1:]
    return P, coloured


def run_lean(text):
    with tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False) as f:
        f.write(text)
    try:
        res = subprocess.run([SPECCHECK, f.name], capture_output=True, text=True)
    finally:
        os.unlink(f.name)
    out, errors = {}, []
    for line in res.stdout.splitlines():
        head, _, rest = line.partition(" | ")
        kind, _, ident = head.partition(" ")
        if kind == "RESULT":
            parts = [p.split() for p in rest.split(" | ")]
            out[int(ident)] = {p[0]: [int(x) for x in p[1:]] for p in parts}
        elif kind == "ERROR": errors.append(line)
    if res.returncode != 0 or res.stderr.strip():
        errors.append(f"speccheck: exit code {res.returncode}, {res.stderr.strip()[:300]}")
    return out, errors


def case(job):
    tag, n, edges, rot, patterns, mutation = job
    t0 = time.time()
    edges = [tuple(e) for e in edges]
    m = len(edges)
    rng = random.Random(f"{SEED} {tag}")
    indep = lambda e, f: e != f and not (set(edges[e]) & set(edges[f]))
    tally, notes, text, expected = collections.Counter(), [], "", []
    for i in range(patterns):
        sign = {(e, f): rng.choice((1, -1)) for e in range(m) for f in range(e + 1, m) if indep(e, f)}
        orders = []
        for e in range(m):
            o = [f for f in range(m) if indep(e, f)]
            rng.shuffle(o); orders.append(o)
        P = lit.Pattern(n, edges, dict(rot), sign, orders)
        coloured, t_total, t_false, t_odd = [], 0, 0, 0
        for (u, e1, e2, r) in lit.triangles_of(P):
            assert e1 < e2
            sides = (e1, e2, r)
            vs = [v for v in range(n) if v != u and rng.random() < 0.5]
            xs = [(a, b) for a in range(m) for b in range(a + 1, m)
                  if a not in sides and b not in sides and indep(a, b) and rng.random() < 0.5]
            coloured.append(((u, e1, e2, r), (vs, xs)))
            a, b, c = t_counts(P, u, e1, e2, r, set(vs), set(xs))
            t_total += a; t_false += b; t_odd += c
        text += records(i, *sent(P, coloured, mutation))
        expected.append((k_counts(P), len(coloured), t_total, t_false, t_odd))
    lean, errors = run_lean(text)
    notes += [f"  ERROR {tag}: {e}" for e in errors]
    for i, ((per_cut, k1, k2), triangles, t_total, t_false, t_odd) in enumerate(expected):
        if i not in lean:
            notes.append(f"  ERROR {tag}, pattern {i}: no result from Lean"); continue
        L = lean[i]
        bad = []
        if L["Kr"] != per_cut:
            bad.append(f"false instances of (K) for each cut edge: Lean {L['Kr']}, counted here {per_cut}")
        if (L["K1"][2], L["K2"][2]) != (k1, k2):
            bad.append(f"false instances of (K1), (K2): Lean {(L['K1'][2], L['K2'][2])}, counted here {(k1, k2)}")
        if L["TRI"] != [2 * triangles, 2 * triangles, L["TRI"][2]]:
            bad.append(f"triangles: Lean {L['TRI'][:2]}, here {triangles} (expected twice as many, all with colours)")
        if (L["T"][0], L["T"][2], L["T"][3]) != (2 * t_total, 2 * t_false, 2 * t_odd):
            bad.append(f"(T) instances, false, colours must differ: Lean {(L['T'][0], L['T'][2], L['T'][3])}, "
                       f"twice the numbers counted here {(2 * t_total, 2 * t_false, 2 * t_odd)}")
        if L["PROVED"][1:] != [int(f == 0) for f in per_cut] or L["PROVED"][0] != int(sum(per_cut) + t_false == 0):
            bad.append(f"the proved functions answer {L['PROVED']}")
        tally["patterns"] += 1
        tally["cut edges"] += len(per_cut); tally["cut edges with (K) true"] += sum(f == 0 for f in per_cut)
        for k in ("K1", "K2", "T"):
            tally[k] += L[k][0]; tally[k + " false"] += L[k][2]
        tally["T odd"] += L["T"][3]; tally["triangles"] += triangles
        if bad:
            tally["wrong"] += 1
            notes.append(f"  DISAGREEMENT {tag}, pattern {i}: " + "; ".join(bad))
    tally["wrong"] += len(errors) + sum(1 for i in range(patterns) if i not in lean)
    return tag, tally, notes, time.time() - t0


if __name__ == "__main__":
    argv = sys.argv[1:]
    workers = 3
    if argv[:1] == ["-j"]: workers = int(argv[1]); argv = argv[2:]
    if not os.path.exists(SPECCHECK): sys.exit(f"missing {SPECCHECK}: build it with\n    cd lean/formula && lake build speccheck")
    jobs = [job for N in range(5, 15) for job in graphs.instances(N)]
    if "quick" in argv or "selftest" in argv: jobs = jobs[::8]
    t0 = time.time()
    if "selftest" in argv:
        # every change of a convention must be noticed: the counts differ for (nearly) every pattern
        for mutation in ("signs", "orders", "rotations", "direction", "colour"):
            with Pool(workers) as pool:
                wrong = sum(tally["wrong"] for tag, tally, notes, secs in pool.imap(case, [job + (2, mutation) for job in jobs]))
            print(f"selftest, {mutation} changed in the data for Lean: the counts differ for {wrong} of {2 * len(jobs)} patterns")
        sys.exit(0)
    total = collections.Counter()
    with Pool(workers) as pool:
        for tag, tally, notes, secs in pool.imap(case, [job + (PATTERNS, None) for job in jobs]):
            total += tally
            print(f"{tag:26s} {tally['patterns']} patterns: false/all instances  (K1) {tally['K1 false']}/{tally['K1']}  "
                  f"(K2) {tally['K2 false']}/{tally['K2']}  (T) {tally['T false']}/{tally['T']}   "
                  f"{'same counts' if not tally['wrong'] else 'DIFFERENT'}  [{secs:.0f}s]", flush=True)
            for note in notes: print(note, flush=True)
    print(f"\n{len(jobs)} cases, {total['patterns']} random patterns with random colours for {total['triangles']:,} triangles")
    print(f"    {'':6s}{'instances in Lean':>20s}{'false':>16s}")
    for k in ("K1", "K2", "T"):
        print(f"    ({k}){'':{4 - len(k)}s}{total[k]:20,d}{total[k + ' false']:16,d}")
    print(f"    instances of (T) in which the colours must differ: {total['T odd']:,}")
    print(f"    cut edges: {total['cut edges']:,}, of which with every instance of (K) true: {total['cut edges with (K) true']:,}")
    print(f"    patterns for which a count in Lean differs from the count made here: {total['wrong']}")
    print(f"time {time.time() - t0:.0f}s")
    ok = total["wrong"] == 0 and total["patterns"] == PATTERNS * len(jobs)
    print("RESULT:", "on every pattern, Lean and the direct count find the same numbers of false instances of (K1), (K2) "
          "for every cut edge, and of (T)" if ok else "SOMETHING IS WRONG")
    sys.exit(0 if ok else 1)
