"""The cases: figure-eights, dumbbells and theta graphs without a cycle of length 4, each with two
rotation systems (Lemmas 3.1 and 3.2 of the paper).

A graph is returned as (n, edges, rotations): the vertices are 0 .. n-1, an edge is a pair
(tail, head), and a rotation system is a dictionary that gives, for every vertex of degree above 2,
the counterclockwise list of the indices of its edges.  (At a vertex of degree 2 there is nothing
to choose.)

In file names and logs a figure-eight is called "wedge".
"""


def figure_eight(p, q):
    """Cycles of lengths p and q with the common vertex 0.
    Rotation systems: the two cycles touch at the common vertex, or they cross there."""
    a = [0] + list(range(1, p))
    b = [0] + list(range(p, p + q - 1))
    edges = [(a[i], a[(i + 1) % p]) for i in range(p)] + [(b[i], b[(i + 1) % q]) for i in range(q)]
    a0, a1, b0, b1 = 0, p - 1, p, p + q - 1          # the edges at vertex 0: two of each cycle
    touch = {0: [a0, a1, b0, b1]}
    cross = {0: [a0, b0, a1, b1]}
    return p + q - 1, edges, [touch, cross]


def dumbbell(p, q, l):
    """Cycles of lengths p and q joined by a path of l >= 1 edges.
    Rotation systems: the two rotations at the second vertex of degree 3.  (They are exchanged by
    reversing the second cycle, so one of them would suffice.)"""
    edges = [(i, (i + 1) % p) for i in range(p)]
    prev = 0
    nxt = p
    path = []
    for j in range(l):
        edges.append((prev, nxt)); path.append(len(edges) - 1); prev = nxt; nxt += 1
    hub2 = prev                      # last vertex of the path is on the second cycle
    cyc = [hub2] + list(range(nxt, nxt + q - 1))
    first = len(edges)
    for i in range(q):
        edges.append((cyc[i], cyc[(i + 1) % q]))
    last = len(edges) - 1
    n = nxt + q - 1
    r1 = [0, p - 1, path[0]]
    rots = []
    for r2 in ([path[-1], first, last], [path[-1], last, first]):
        rots.append({0: r1, hub2: r2})
    return n, edges, rots


def theta(a, b, c):
    """Vertices 0 and 1 joined by three paths of a, b, c edges.
    Rotation systems: the three paths leave the two vertices in the same or in opposite order."""
    n = 2
    edges = []
    ends0, ends1 = [], []
    for L in (a, b, c):
        prev = 0
        for j in range(L):
            nxt = 1 if j == L - 1 else n
            if nxt != 1: n += 1
            edges.append((prev, nxt))
            if j == 0: ends0.append(len(edges) - 1)
            if j == L - 1: ends1.append(len(edges) - 1)
            prev = nxt
    rots = [{0: ends0, 1: ends1}, {0: ends0, 1: [ends1[0], ends1[2], ends1[1]]}]
    return n, edges, rots


BUILDERS = {"wedge": figure_eight, "dumbbell": dumbbell, "theta": theta}


def cases(N):
    """All figure-eights, dumbbells and theta graphs with exactly N vertices and without a cycle of
    length 4, as (kind, parameters)."""
    out = []
    for p in range(3, N):                                   # figure-eights: p + q - 1 = N
        q = N + 1 - p
        if p <= q and q >= 3 and 4 not in (p, q):
            out.append(("wedge", (p, q)))
    for p in range(3, N):                                   # dumbbells: p + q + l - 1 = N
        for q in range(p, N):
            l = N + 1 - p - q
            if l >= 1 and 4 not in (p, q):
                out.append(("dumbbell", (p, q, l)))
    for a in range(1, N):                                   # theta graphs: a + b + c - 1 = N
        for b in range(a, N):
            c = N + 1 - a - b
            if c >= b and not (a == 1 and b == 1) and 4 not in (a + b, a + c, b + c):
                out.append(("theta", (a, b, c)))
    return out


def instances(N):
    """The formulas for N vertices: (tag, n, edges, rotation system) for every case and each of its
    two rotation systems."""
    for kind, args in cases(N):
        n, edges, rots = BUILDERS[kind](*args)
        assert n == N and len(edges) == N + 1
        for k, rot in enumerate(rots):
            yield f"{kind}_{'_'.join(map(str, args))}_rot{k}", n, edges, rot
