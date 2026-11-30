#!/usr/bin/env python3
"""graphs2.py -- graph constructors, rotation systems, and the family of the main run."""
from itertools import permutations, product


def incidence(n, edges):
    inc = [[] for _ in range(n)]
    for i, (t, h) in enumerate(edges):
        inc[t].append(i)
        inc[h].append(i)
    return inc


def cycle(n):
    return n, [(i, (i + 1) % n) for i in range(n)]


def cycle_with_tails(n, tails):
    """cycle 0..n-1 plus pendant paths: tails = list of (vertex, number of edges)"""
    edges = [(i, (i + 1) % n) for i in range(n)]
    nv = n
    for v, length in tails:
        prev = v
        for _ in range(length):
            edges.append((prev, nv))
            prev = nv
            nv += 1
    return nv, edges


def double_star():
    """edge 1-2 with two pendant edges at each end (vertices 0..5)"""
    return 6, [(1, 2), (1, 0), (1, 3), (2, 4), (2, 5)]


def figure_eight(p, q):
    edges = [(i, (i + 1) % p) for i in range(p)]
    path = [0] + list(range(p, p + q - 1)) + [0]
    edges += [(path[i], path[i + 1]) for i in range(q)]
    return p + q - 1, edges


def dumbbell(p, q, l):
    edges = [(i, (i + 1) % p) for i in range(p)]
    edges += [(p + i, p + (i + 1) % q) for i in range(q)]
    path = [0] + list(range(p + q, p + q + l - 1)) + [p]
    edges += [(path[i], path[i + 1]) for i in range(l)]
    return p + q + l - 1, edges


def theta(a, b, c):
    nv = 2
    edges = []
    for length in (a, b, c):
        path = [0] + list(range(nv, nv + length - 1)) + [1]
        nv += length - 1
        edges += [(path[i], path[i + 1]) for i in range(length)]
    return nv, edges


def all_rotation_systems(n, edges):
    """every vertex of degree d >= 3 gets each of its (d-1)! cyclic orders"""
    inc = incidence(n, edges)
    branch = [v for v in range(n) if len(inc[v]) >= 3]
    choices = []
    for v in branch:
        first, rest = inc[v][0], inc[v][1:]
        choices.append([[first] + list(p) for p in permutations(rest)])
    for combo in product(*choices):
        yield dict(zip(branch, combo))


def mirror(rot):
    return {v: [c[0]] + c[:0:-1] for v, c in rot.items()}


def rot_key(rot):
    return tuple((v, tuple(rot[v])) for v in sorted(rot))


def rotation_systems_up_to_mirror(n, edges):
    seen = set()
    for rot in all_rotation_systems(n, edges):
        k = rot_key(rot)
        if k in seen:
            continue
        seen.add(k)
        seen.add(rot_key(mirror(rot)))
        yield rot


def family(N):
    """connected graphs with N vertices, N+1 edges, minimum degree 2, no 4-cycle"""
    out = []
    for p in range(3, N + 1):
        q = N + 1 - p
        if q < p:
            break
        if p == 4 or q == 4:
            continue
        out.append(("eight", (p, q)))
    for p in range(3, N + 1):
        for q in range(p, N + 1):
            l = N + 1 - p - q
            if l < 1 or p == 4 or q == 4:
                continue
            out.append(("dumbbell", (p, q, l)))
    for a in range(1, N + 1):
        for b in range(max(a, 2), N + 1):
            c = N + 1 - a - b
            if c < b:
                continue
            if 4 in (a + b, a + c, b + c):
                continue
            out.append(("theta", (a, b, c)))
    return out


def build(kind, params):
    if kind == "eight":
        return figure_eight(*params)
    if kind == "dumbbell":
        return dumbbell(*params)
    if kind == "theta":
        return theta(*params)
    raise ValueError(kind)


if __name__ == "__main__":
    import networkx as nx

    for N in range(5, 14):
        fam = family(N)
        graphs = []
        for kind, params in fam:
            n, edges = build(kind, params)
            assert n == N and len(edges) == N + 1
            G = nx.Graph(edges)
            assert G.number_of_nodes() == N and G.number_of_edges() == N + 1  # simple
            assert nx.is_connected(G) and min(d for _, d in G.degree()) >= 2
            assert not any(len(c) == 4 for c in nx.simple_cycles(G)), (kind, params)
            graphs.append(G)
        for i in range(len(graphs)):
            for j in range(i):
                assert not nx.is_isomorphic(graphs[i], graphs[j])
        nform = sum(len(list(rotation_systems_up_to_mirror(*build(k, p)))) for k, p in fam)
        print(N, len(fam), "types;", nform, "formulas;", fam)
