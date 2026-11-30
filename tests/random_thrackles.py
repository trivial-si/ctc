#!/usr/bin/env python3
"""Test 2 of Section 3.3: random thrackles of large graphs.

The graphs of the list of cases with N vertices have no thrackle to test the formulas against, but
they have thrackles after one edge is deleted.  For every such graph and several choices of the
deleted edge (next to a vertex of degree 3 or 4, and in the middle of a path), the enumeration
program of tests/engine produces COUNT random thrackles of the remaining graph.  The crossing
pattern of each of them must be a solution of the formula of that graph.  A thrackle that is not a
solution would mean that the formulas are too strong.

Each pattern is also tried with all signs reversed.  That is the pattern of the mirror image,
except that the rotation system is kept; it is a solution when the mirror image has the same
rotation system, and usually not otherwise.  So the number of reversed patterns that are accepted
should be small but need not be zero; that it is small shows that the signs matter.

usage:  python3 tests/random_thrackles.py N [COUNT] [SEED]         (defaults: COUNT 10, SEED 1)
Time: 17 minutes for N = 13 (142 graphs), 36 minutes for N = 14 (175 graphs).
Recorded output: data/random_thrackles_13.txt, data/random_thrackles_14.txt.
"""
import subprocess, sys, time
from common import ENGINE_SAMPLE, formula_vars, need
from thrackle import graphs


def parse(line, m):
    cross, rots = line.split("|")[:2]
    orders, sg = [], {}
    for e, part in enumerate(cross.split(";")):
        row = []
        for tok in filter(None, part.split(",")):
            g = int(tok[:-1]); row.append(g)
            sg[(g, e)] = 1 if tok[-1] == "+" else -1        # g passes from the left of e to its right
        orders.append(row)
    assert len(orders) == m
    for (g, e), v in sg.items():
        assert sg[(e, g)] == -v, "the dump is not antisymmetric"
    rot = {}
    for chunk in filter(None, rots.split("v")):
        u, lst = chunk.split(":")
        rot[int(u)] = [int(t[:-1]) for t in lst.split()]
    return orders, sg, rot



class Checker:
    """the formula of a graph, one solver per rotation system that occurs"""
    def __init__(self, n, edges):
        self.n, self.edges, self.cache = n, edges, {}

    def solver(self, rot):
        from pysat.solvers import Solver
        key = tuple(sorted((u, tuple(l)) for u, l in rot.items()))
        if key not in self.cache:
            cnf, sv, ov = formula_vars(self.n, self.edges, rot)
            self.cache[key] = (Solver(name="cadical153", bootstrap_with=cnf.clauses), sv, ov)
        return self.cache[key]

    def accepts(self, orders, sg, rot, flip):
        s, sv, ov = self.solver(rot)
        pos = [{f: i for i, f in enumerate(row)} for row in orders]
        assume = []
        for (e, f), v in sv.items():
            val = (sg[(e, f)] == 1) != flip
            assume.append(v if val else -v)
        for (e, f, g), v in ov.items():
            assume.append(v if pos[e][f] < pos[e][g] else -v)
        return s.solve(assumptions=assume)


def is_connected(n, edges):
    adj = {u: [] for u in range(n)}
    for a, b in edges: adj[a].append(b); adj[b].append(a)
    seen, stack = {0}, [0]
    while stack:
        u = stack.pop()
        for w in adj[u]:
            if w not in seen: seen.add(w); stack.append(w)
    return len(seen) == n


def deletions(n, edges):
    """one edge next to a branch vertex and one middle edge of every branch path, bridges excluded"""
    deg = [0] * n
    for a, b in edges: deg[a] += 1; deg[b] += 1
    inc = {u: [i for i, e in enumerate(edges) if u in e] for u in range(n)}
    picks, used = [], set()
    for h in [u for u in range(n) if deg[u] > 2]:
        for first in inc[h]:
            if first in used: continue
            path, u, e = [first], h, first
            while True:
                w = edges[e][0] if edges[e][1] == u else edges[e][1]
                if deg[w] != 2: break
                e = [x for x in inc[w] if x != e][0]; path.append(e); u = w
            used.update(path)
            for i in {0, len(path) // 2}:
                rest = edges[:path[i]] + edges[path[i] + 1:]
                if is_connected(n, rest): picks.append(path[i])
    return sorted(set(picks))


def ordered(n, edges):
    """edge order for the engine: the cycle first (if any), then the rest, every edge leaving a placed vertex"""
    adj = {u: [] for u in range(n)}
    for i, (a, b) in enumerate(edges): adj[a].append((b, i)); adj[b].append((a, i))
    live = {u: len(adj[u]) for u in range(n)}
    gone = set()
    leaves = [u for u in range(n) if live[u] == 1]
    while leaves:                                    # strip trees to find the cycle
        u = leaves.pop(); gone.add(u)
        for w, _ in adj[u]:
            if w not in gone:
                live[w] -= 1
                if live[w] == 1: leaves.append(w)
    core = [u for u in range(n) if u not in gone]
    out, placed, done = [], set(), set()
    if len(core) >= 3:
        start = core[0]; u = start; prev_edge = None
        while True:
            w, i = [(w, i) for w, i in adj[u] if w not in gone and i != prev_edge and i not in done][0]
            out.append((u, w)); done.add(i); placed.update((u, w)); prev_edge = i; u = w
            if u == start: break
    else:
        placed.add(0)
    grew = True
    while grew:
        grew = False
        for i, (a, b) in enumerate(edges):
            if i in done: continue
            if a in placed or b in placed:
                out.append((a, b) if a in placed else (b, a)); done.add(i); placed.update((a, b)); grew = True
    assert len(out) == len(edges)
    return out



if __name__ == "__main__":
    if len(sys.argv) < 2: sys.exit(__doc__)
    need(ENGINE_SAMPLE)
    N = int(sys.argv[1])
    count = int(sys.argv[2]) if len(sys.argv) > 2 else 10
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    total = rejected = reversed_ok = short = graphs_done = 0
    t00 = time.time()
    for kind, args in graphs.cases(N):
        n, edges, _ = graphs.BUILDERS[kind](*args)
        edges = [tuple(e) for e in edges]
        for d in deletions(n, edges):
            rest = ordered(n, edges[:d] + edges[d + 1:])
            flat = [str(x) for uv in rest for x in uv]
            res = subprocess.run([ENGINE_SAMPLE, str(seed), str(count), "20000000"] + flat,
                                 capture_output=True, text=True)
            out = res.stdout.splitlines()          # return code 1 only means: fewer than COUNT samples
            if res.returncode not in (0, 1): sys.exit(f"{ENGINE_SAMPLE} failed: {res.stderr[:300]}")
            ck = Checker(n, rest)
            ok = rev = 0
            for line in out:
                orders, sg, rot = parse(line, len(rest))
                ok += bool(ck.accepts(orders, sg, rot, False))
                rev += bool(ck.accepts(orders, sg, rot, True))
            for sol, _, _ in ck.cache.values(): sol.delete()
            total += len(out); rejected += len(out) - ok; reversed_ok += rev; short += len(out) < count; graphs_done += 1
            flag = "ok" if ok == len(out) else "REJECTED"
            print(f"{kind:9s} {str(args):12s} minus edge {d:2d} {str(edges[d]):9s}: thrackles {len(out):3d}, accepted {ok:3d}, "
                  f"accepted with signs reversed {rev:3d}  {flag}", flush=True)
    print(f"N={N}: {graphs_done} graphs, {total} thrackles, rejected {rejected}, accepted with signs reversed {reversed_ok}, "
          f"graphs with fewer than {count} samples: {short}  [{time.time() - t00:.0f}s]", flush=True)
    sys.exit(1 if rejected or total == 0 or short else 0)
