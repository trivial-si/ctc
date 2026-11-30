#!/usr/bin/env python3
"""The periodic pattern of octagons and decagons of Remark 4.5 (Figure 5 of the paper), on a k x k
torus: 7 vertices and 9 edges for every cell, all short cycles of length 8, 10 or 14, and the
smallest connected subgraph with two cycles has 15 vertices, so that hypothesis (H) holds.

usage:  python3 tests/pattern_check.py [k]        (default k = 6; needs the package networkx)
"""
import itertools, sys
import networkx as nx

def build(k):
    G = nx.Graph()
    for i in range(k):
        for j in range(k):
            Q = lambda a, b: ("Q", a % k, b % k)
            T, B = ("T", i, j), ("B", i, j)
            Bup = ("B", i, (j + 1) % k)
            M = [("M", n, i, j) for n in range(4)]
            G.add_edge(T, B)
            path = [T, M[0], Q(i + 1, j), M[1], Bup, M[2], Q(i, j), M[3], T]      # the octagon of cell (i, j)
            for a, b in zip(path, path[1:]):
                G.add_edge(a, b)
    return G

def short_cycles(G, maxlen):
    """all simple cycles of length <= maxlen, as frozensets of edges"""
    out = set()
    for start in G:
        stack = [(start, [start])]
        while stack:
            v, path = stack.pop()
            for w in G[v]:
                if w == start and len(path) >= 3:
                    out.add(frozenset(frozenset(e) for e in zip(path, path[1:] + [start])))
                elif w not in path and w > start and len(path) < maxlen:
                    stack.append((w, path + [w]))
    return out

k = int(sys.argv[1]) if len(sys.argv) > 1 else 6
G = build(k)
n, m = G.number_of_nodes(), G.number_of_edges()
print(f"{k}x{k} torus: n = {n}, m = {m}, m/n = {m/n:.6f} (9/7 = {9/7:.6f}); degrees {sorted(set(d for _, d in G.degree()))}; girth {nx.girth(G)}")
cyc = short_cycles(G, 14)
by_len = {}
for c in cyc: by_len[len(c)] = by_len.get(len(c), 0) + 1
print("cycles of length <= 14 by length:", dict(sorted(by_len.items())))
verts = {c: frozenset(v for e in c for v in e) for c in cyc}
dist = dict(nx.all_pairs_shortest_path_length(G, cutoff=8))
best = 10 ** 9
cl = list(cyc)
for a in range(len(cl)):
    Va = verts[cl[a]]
    for b in range(a + 1, len(cl)):
        Vb = verts[cl[b]]
        common = len(Va & Vb)
        if common:
            size = len(Va | Vb)
        else:
            d = min((dist[u].get(v, 99) for u in Va for v in Vb), default=99)
            size = len(Va) + len(Vb) + d - 1
        best = min(best, size)
print("smallest number of vertices of a connected subgraph with two cycles (cycles up to length 14):", best)
