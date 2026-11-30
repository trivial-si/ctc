#!/usr/bin/env python3
"""Lemma 2.9 of the paper on examples: the conditions as printed do not notice
  (a) the redirection of an edge g: its direction reversed, sgn(g, f) negated for every f, the
      order along g reversed;
  (b) a reflection: all signs negated, the rotation at every vertex reversed.

The conditions are those of tests/literal_check.py (`triangle_ok` for one triangle, `cut_ok` for
one cut edge).  For every rotation system of the graphs of that test, three kinds of abstract
patterns are taken: solutions of the formula, solutions changed in one to three places, and random
patterns.  For each pattern, each edge g in (a), and (b), the verdict of (T) for every triangle and
the verdict of (K) for every cut edge must be the same before and after the operation.

usage:  python3 tests/symmetry_check.py        half a minute; needs the package python-sat
Recorded output: data/symmetry_check.txt
"""
import itertools, random, sys, time
from common import solutions
from literal_check import Pattern, triangle_ok, cut_ok, small_graphs, larger_graphs, prune


def verdicts(P):
    """the verdict of (T) for every triangle (u; e1, e2; r) and of (K) for every cut edge r"""
    out = {}
    for u in range(P.n):
        for e1, e2 in itertools.combinations(P.at[u], 2):
            for r in range(P.m):
                if P.indep(r, e1) and P.indep(r, e2):
                    out[("T", u, e1, e2, r)] = triangle_ok(P, u, e1, e2, r)
    for r in range(P.m):
        out[("K", r)] = cut_ok(P, r)
    return out


def redirect(n, edges, rot, sign, orders, g):
    """operation (a) for the edge g"""
    a, b = edges[g]
    edges2 = edges[:g] + [(b, a)] + edges[g + 1:]
    sign2 = {k: (-v if g in k else v) for k, v in sign.items()}
    orders2 = [list(reversed(o)) if e == g else list(o) for e, o in enumerate(orders)]
    return Pattern(n, edges2, rot, sign2, orders2)


def reflect(n, edges, rot, sign, orders):
    """operation (b)"""
    rot2 = {v: list(reversed(lst)) for v, lst in rot.items()}
    return Pattern(n, edges, rot2, {k: -v for k, v in sign.items()}, [list(o) for o in orders])


def changed(sign, orders, rng):
    """a pattern changed in one to three places: a sign, or two neighbours in an order"""
    s = dict(sign); o = [list(x) for x in orders]
    for _ in range(rng.choice((1, 1, 2, 3))):
        if rng.random() < 0.5:
            k = rng.choice(sorted(s)); s[k] = -s[k]
        else:
            e = rng.choice([e for e in range(len(o)) if len(o[e]) >= 2])
            i = rng.randrange(len(o[e]) - 1)
            o[e][i], o[e][i + 1] = o[e][i + 1], o[e][i]
    return s, o


def random_pattern(sign, orders, rng):
    s = {k: rng.choice((1, -1)) for k in sign}
    o = [rng.sample(x, len(x)) for x in orders]
    return s, o


if __name__ == "__main__":
    rng = random.Random(20261127)
    t0 = time.time()
    patterns = accepted = compared = true = differences = 0
    for name, (n, edges, rots) in list(small_graphs()) + list(larger_graphs()):
        edges = list(edges)
        for i, rot in enumerate(rots):
            rot = prune(n, edges, rot)
            seeds = solutions(n, edges, rot, limit=20)
            if seeds:
                sample = seeds[:6] + [changed(*rng.choice(seeds), rng) for _ in range(12)]
                sample += [random_pattern(*seeds[0], rng) for _ in range(6)]
            else:           # no solution: random patterns, with the keys of a pattern of this graph
                m = len(edges)
                ind = lambda e, f: e != f and not (set(edges[e]) & set(edges[f]))
                sign0 = {(e, f): 1 for e in range(m) for f in range(e + 1, m) if ind(e, f)}
                orders0 = [[f for f in range(m) if ind(e, f)] for e in range(m)]
                sample = [random_pattern(sign0, orders0, rng) for _ in range(24)]
            bad = 0
            for sign, orders in sample:
                before = verdicts(Pattern(n, edges, rot, sign, orders))
                patterns += 1; accepted += all(before.values())
                images = [redirect(n, edges, rot, sign, orders, g) for g in range(len(edges))]
                images.append(reflect(n, edges, rot, sign, orders))
                for Q in images:
                    after = verdicts(Q)
                    assert after.keys() == before.keys()
                    compared += len(before); true += sum(before.values())
                    bad += sum(before[k] != after[k] for k in before)
            differences += bad
            print(f"  {name}{f', rotation {i}' if len(rots) > 1 else ''}: {len(sample)} patterns, "
                  f"{len(edges)} redirections and the reflection of each: {'SAME' if not bad else f'{bad} DIFFERENT'}", flush=True)
    print(f"patterns {patterns:,} (accepted by the printed conditions: {accepted:,}); verdicts compared {compared:,} "
          f"(true {true:,}, false {compared - true:,}); differences {differences}  [{time.time() - t0:.0f}s]")
    print("RESULT:", "the verdicts never change" if not differences else "DIFFERENCES FOUND")
    sys.exit(1 if differences else 0)
