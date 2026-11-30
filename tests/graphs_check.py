#!/usr/bin/env python3
"""The list of cases (Lemmas 3.1 and 3.2 of the paper), checked against an enumeration that does not
use the classification into figure-eights, dumbbells and theta graphs.

usage:  python3 tests/graphs_check.py [--no-lean] [--max 16]          (under a minute)
    --max 15    also the graphs with 15 vertices (the default is 14, the range of the paper)
Needs Python 3 only; for part 3 the program `cases` (cd lean/formula && lake build cases).
Recorded output: data/graphs_check.txt

1. Lemma 3.1.  For N = 5 .. 14, all connected graphs with N vertices and N + 1 edges, minimum
   degree at least 2 and no cycle of length 4 are listed up to isomorphism, as follows.  Such a
   graph is a spanning tree and two further edges, and every leaf of the tree is an end of one of
   the two; so the tree has at most 4 leaves.  The trees with at most 4 leaves are made by adding
   leaves one at a time (removing a leaf from such a tree gives such a tree), and to each of them
   all pairs of further edges are added.  The result is compared, up to isomorphism, with the list
   of thrackle/graphs.py: the two lists must be the same, without repetitions, and the numbers of
   graphs must be those of Table 1.  The same enumeration with cycles of length 4 allowed gives
   the number of graphs with at most 12 vertices that the paper quotes after Lemma 3.1.

2. Lemma 3.2.  For every graph of the list, all rotation systems are formed (6 for a figure-eight,
   4 for a dumbbell and for a theta graph) and their orbits under reversal and under the
   automorphisms of the graph, which are computed and not assumed.  There must be two orbits for a
   figure-eight and for a theta graph and one for a dumbbell, and the two rotation systems of
   thrackle/graphs.py must meet every orbit.

3. The Lean list.  The program lean/formula/.lake/build/bin/cases prints the cases as they are
   defined in lean/formula/ThrackleFormula/Graphs.lean; this is the list to which the theorem
   `no_pattern_of_lrat` is applied.  It must be the list of thrackle/graphs.py: the same names,
   numbers of vertices, directed edges in the same order, and rotation systems.

Isomorphism is decided by a canonical form: the smallest list of edges over all ways of numbering
the vertices in breadth-first order.  The automorphisms are the numberings that give this list.
"""
import ast, itertools, os, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
from thrackle import graphs          # noqa: E402

CASES = os.path.join(os.path.dirname(HERE), "lean", "formula", ".lake", "build", "bin", "cases")
TABLE1 = {  # vertices: figure-eights, dumbbells, theta graphs (Table 1 of the paper; 15, 16: the later runs)
    5: (1, 0, 0), 6: (0, 1, 1), 7: (1, 1, 2), 8: (1, 2, 4), 9: (2, 3, 5),
    10: (2, 5, 7), 11: (3, 7, 9), 12: (3, 10, 11), 13: (4, 13, 13), 14: (4, 17, 16), 15: (5, 21, 18),
    16: (5, 26, 21)}
ALLOWING_4_CYCLES_UP_TO_12 = 126     # quoted after Lemma 3.1


def numberings(n, adj):
    """all numberings of the vertices of a connected graph in breadth-first order"""
    def rec(num, queue, i):
        if i == len(queue):
            if len(num) == n: yield num
            return
        new = [w for w in adj[queue[i]] if w not in num]
        for perm in itertools.permutations(new):
            num2 = dict(num)
            for w in perm: num2[w] = len(num2)
            yield from rec(num2, queue + list(perm), i + 1)
    for root in range(n):
        yield from rec({root: 0}, [root], 0)


def adjacency(n, edges):
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append(b); adj[b].append(a)
    return adj


def code(edges, num):
    return tuple(sorted((min(num[a], num[b]), max(num[a], num[b])) for a, b in edges))


def canon(n, edges, with_numberings=False):
    """the canonical form; with_numberings: also all numberings that give it"""
    best, which = None, []
    for num in numberings(n, adjacency(n, edges)):
        c = code(edges, num)
        if best is None or c < best: best, which = c, [num]
        elif c == best and with_numberings: which.append(num)
    assert best is not None, "the graph is not connected"
    return (best, which) if with_numberings else best


def trees(N, max_leaves=4):
    """all trees with N vertices and at most max_leaves leaves, up to isomorphism, as lists of edges"""
    level = {canon(2, [(0, 1)]): [(0, 1)]}
    for n in range(2, N):
        nxt = {}
        for edges in level.values():
            for v in range(n):
                new = edges + [(v, n)]
                deg = [0] * (n + 1)
                for a, b in new: deg[a] += 1; deg[b] += 1
                if sum(d == 1 for d in deg) <= max_leaves:
                    nxt.setdefault(canon(n + 1, new), new)
        level = nxt
    return list(level.values())


def has_4_cycle(n, edges):
    adj = [set(a) for a in adjacency(n, edges)]
    return any(len(adj[a] & adj[b]) >= 2 for a in range(n) for b in range(a + 1, n))


def enumerate_graphs(N, allow_4_cycles=False):
    """canonical forms of all connected graphs with N vertices, N + 1 edges and minimum degree >= 2
    (and without a cycle of length 4, unless allow_4_cycles)"""
    found = set()
    for tree in trees(N):
        present = {(min(a, b), max(a, b)) for a, b in tree}
        deg = [0] * N
        for a, b in tree: deg[a] += 1; deg[b] += 1
        leaves = {v for v in range(N) if deg[v] == 1}
        rest = [(a, b) for a in range(N) for b in range(a + 1, N) if (a, b) not in present]
        for e, f in itertools.combinations(rest, 2):
            if not leaves <= set(e) | set(f): continue
            g = tree + [e, f]
            if not allow_4_cycles and has_4_cycle(N, g): continue
            found.add(canon(N, g))
    return found


def cyclic(lst):
    """a cyclic order as a tuple that starts with its smallest element"""
    i = lst.index(min(lst))
    return tuple(lst[i:] + lst[:i])


def orbits(n, edges, rots):
    """(number of orbits of rotation systems under reversal and automorphisms, the orbits of rots)"""
    m = len(edges)
    at = {u: [e for e in range(m) if u in edges[e]] for u in range(n)}
    branch = [u for u in range(n) if len(at[u]) > 2]
    systems = []
    for choice in itertools.product(*[[(at[u][0],) + p for p in itertools.permutations(at[u][1:])] for u in branch]):
        systems.append(tuple(zip(branch, choice)))
    best, nums = canon(n, edges, with_numberings=True)
    back = {i: v for v, i in nums[0].items()}
    index = {frozenset(e): i for i, e in enumerate(edges)}
    maps = [lambda rs: tuple(sorted((u, cyclic(list(reversed(r)))) for u, r in rs))]       # reversal
    for num in nums:                                                                       # automorphisms
        phi = {v: back[num[v]] for v in range(n)}
        emap = [index[frozenset((phi[a], phi[b]))] for a, b in edges]
        maps.append(lambda rs, phi=phi, emap=emap: tuple(sorted((phi[u], cyclic([emap[e] for e in r])) for u, r in rs)))
    orbit_of, count = {}, 0
    for s in systems:
        if s in orbit_of: continue
        todo, orbit_of[s] = [s], count
        while todo:
            t = todo.pop()
            for f in maps:
                u = f(t)
                assert u in set(systems), "a map leaves the set of rotation systems"
                if u not in orbit_of: orbit_of[u] = count; todo.append(u)
        count += 1
    given = [orbit_of[tuple(sorted((u, cyclic(list(r))) for u, r in rot.items()))] for rot in rots]
    return count, len(systems), len(nums), given


if __name__ == "__main__":
    t0 = time.time()
    bad = 0
    top = int(sys.argv[sys.argv.index("--max") + 1]) if "--max" in sys.argv else 14
    assert 5 <= top <= max(TABLE1)
    print("1. Lemma 3.1: connected graphs with N vertices, N + 1 edges, minimum degree >= 2, no cycle of length 4")
    print("    N  trees  graphs  list   (figure-eights, dumbbells, theta graphs)")
    total = 0
    for N in range(5, top + 1):
        found = enumerate_graphs(N)
        listed = {}
        for kind, args in graphs.cases(N):
            n, edges, rots = graphs.BUILDERS[kind](*args)
            assert n == N and len(edges) == N + 1 and not has_4_cycle(n, edges)
            assert min(len(a) for a in adjacency(n, edges)) >= 2 and len(set(map(frozenset, edges))) == len(edges)
            listed.setdefault(canon(n, edges), []).append((kind, args))
        kinds = tuple(sum(k == kind for k, _ in graphs.cases(N)) for kind in ("wedge", "dumbbell", "theta"))
        ok = set(listed) == found and all(len(v) == 1 for v in listed.values()) and kinds == TABLE1[N]
        bad += not ok
        total += len(found)
        print(f"   {N:2d}  {len(trees(N)):5d}  {len(found):6d}  {len(graphs.cases(N)):4d}   {kinds}   {'same' if ok else 'DIFFERENT'}")
    print(f"   all: {total} graphs")
    bad += total != sum(sum(TABLE1[N]) for N in range(5, top + 1))          # 148 up to 14 vertices
    with4 = sum(len(enumerate_graphs(N, allow_4_cycles=True)) for N in range(4, 13))
    print(f"   with cycles of length 4 allowed, at most 12 vertices: {with4} graphs (the paper says {ALLOWING_4_CYCLES_UP_TO_12})")
    bad += with4 != ALLOWING_4_CYCLES_UP_TO_12

    print("2. Lemma 3.2: orbits of rotation systems under reversal and automorphisms")
    stats = {}
    for N in range(5, top + 1):
        for kind, args in graphs.cases(N):
            n, edges, rots = graphs.BUILDERS[kind](*args)
            count, systems, auts, given = orbits(n, edges, rots)
            expected = 1 if kind == "dumbbell" else 2
            ok = count == expected and set(given) == set(range(count)) and len(rots) == 2
            if not ok:
                bad += 1
                print(f"   {kind} {args}: {systems} rotation systems, {auts} automorphisms, {count} orbits, the two given ones in {given}: WRONG")
            s = stats.setdefault(kind, [0, set(), set(), 0])
            s[0] += 1; s[1].add(systems); s[2].add(count); s[3] = max(s[3], auts)
    for kind, name in (("wedge", "figure-eights"), ("dumbbell", "dumbbells"), ("theta", "theta graphs")):
        s = stats[kind]
        print(f"   {s[0]:3d} {name}: {sorted(s[1])} rotation systems, {sorted(s[2])} orbits, up to {s[3]} automorphisms; "
              f"the two rotation systems of the list meet every orbit")

    print("3. The cases as defined in Lean (lean/formula/ThrackleFormula/Graphs.lean)")
    if "--no-lean" in sys.argv:
        print("   skipped")
    elif not os.path.exists(CASES):
        bad += 1
        print(f"   missing {CASES}: build it with  cd lean/formula && lake build cases   (or pass --no-lean)")
    else:
        out = subprocess.run([CASES] + [str(N) for N in range(5, top + 1)], capture_output=True, text=True, check=True).stdout
        lean = []
        for line in out.splitlines():
            name, n, edges, rot = [part.strip() for part in line.split("|")]
            lean.append((name, int(n), [tuple(e) for e in ast.literal_eval(edges)], {u: list(r) for u, r in ast.literal_eval(rot)}))
        py = [(tag, n, [tuple(e) for e in edges], {u: list(r) for u, r in rot.items()})
              for N in range(5, top + 1) for tag, n, edges, rot in graphs.instances(N)]
        same = lean == py
        bad += not same
        print(f"   {len(lean)} cases in Lean, {len(py)} in thrackle/graphs.py: {'identical' if same else 'DIFFERENT'}")
    print(f"[{time.time() - t0:.0f} s]")
    print("RESULT: " + ("the list of cases is complete, without repetitions, and the same in both programs" if bad == 0
                        else f"{bad} PROBLEMS"))
    sys.exit(1 if bad else 0)
