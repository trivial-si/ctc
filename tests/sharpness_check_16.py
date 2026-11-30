#!/usr/bin/env python3
"""Verify Proposition 4.5 (stretched decagonal honeycomb, Figure 5) on a k x k torus.

Each unit cell has 4 vertices (2 of degree 3, 2 of degree 2) and 5 edges (m/n = 5/4), all faces
are decagons (10-cycles), the graph is bipartite, no cycles of length 12 or 14 occur, and the
smallest connected subgraph with two cycles has 17 vertices — confirming hypothesis (H16).

usage:  python3 tests/sharpness_check_16.py [k]        (default k = 6; requires networkx)
"""
import sys

import networkx as nx


def build_stretched_honeycomb(k):
    """Build the k x k toroidal stretched decagonal honeycomb."""
    G = nx.Graph()
    for i in range(k):
        for j in range(k):
            a = ("A", i, j)
            b = ("B", i, j)
            m1 = ("M1", i, j)
            m2 = ("M2", i, j)
            G.add_edge(a, b)
            G.add_edge(b, m1)
            G.add_edge(m1, ("A", (i + 1) % k, j))
            G.add_edge(b, m2)
            G.add_edge(m2, ("A", i, (j + 1) % k))
    return G


def short_cycles(G, maxlen):
    """All simple cycles of length <= maxlen, as frozensets of edges."""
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


def main():
    k = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    if k < 6:
        raise SystemExit("Please choose k >= 6 so non-contractible torus cycles have length >= 18.")
    G = build_stretched_honeycomb(k)
    n, m = G.number_of_nodes(), G.number_of_edges()
    degs = sorted({d for _, d in G.degree()})
    bip = nx.is_bipartite(G)
    girth = nx.girth(G)
    print(
        f"{k}x{k} stretched honeycomb torus: n = {n}, m = {m}, m/n = {m / n:.6f} (5/4 = 1.250000); "
        f"bipartite = {bip}; degrees = {degs}; girth = {girth}"
    )

    cyc = short_cycles(G, 18)
    by_len = {}
    for c in cyc:
        by_len[len(c)] = by_len.get(len(c), 0) + 1
    by_len = dict(sorted(by_len.items()))
    print("cycles of length <= 18 by length:", by_len)

    verts = {c: frozenset(v for e in c for v in e) for c in cyc}
    dist = dict(nx.all_pairs_shortest_path_length(G, cutoff=8))
    best = 10**9
    cl = list(cyc)
    for a in range(len(cl)):
        va = verts[cl[a]]
        for b in range(a + 1, len(cl)):
            vb = verts[cl[b]]
            if va & vb:
                size = len(va | vb)
            else:
                d = min((dist[u].get(v, 99) for u in va for v in vb), default=99)
                size = len(va) + len(vb) + d - 1
            if size < best:
                best = size
    print("smallest number of vertices of a connected subgraph with two cycles (cycles <= 18):", best)

    assert n == 4 * k * k and m == 5 * k * k
    assert bip and degs == [2, 3] and girth == 10
    assert by_len.get(10) == k * k
    assert 12 not in by_len and 14 not in by_len
    assert best == 17, f"expected min 2-cycle union 17, got {best}"
    print("OK: Proposition 4.5 (H16) sharpness verified.")


if __name__ == "__main__":
    main()
