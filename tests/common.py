"""Shared by the tests: graphs that have thrackles, the formula together with its sign and order
variables, and the two programs of tests/engine."""
import itertools, os, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
from thrackle.formula import formula          # noqa: E402

ENGINE_COUNT = os.path.join(HERE, "engine", "engine_count")
ENGINE_SAMPLE = os.path.join(HERE, "engine", "engine_sample")


def need(program):
    if not os.path.exists(program):
        sys.exit(f"missing {program}: build it with\n"
                 f"    g++ -O2 -o tests/engine/engine_count tests/engine/engine_count.cpp\n"
                 f"    g++ -O2 -o tests/engine/engine_sample tests/engine/engine_sample.cpp")


def formula_vars(n, edges, rot):
    """the formula, and the variables that stand for the signs and the orders of the pattern"""
    cnf, S, O = formula(n, edges, rot)
    svars = {k: cnf.lit(v) for k, v in S.items()}
    ovars = {k: cnf.lit(v) for k, v in O.items()}
    return cnf, svars, ovars


def literals(svars, ovars, sign, orders):
    """an abstract pattern as literals of these variables"""
    pos = [{f: i for i, f in enumerate(o)} for o in orders]
    out = [v if sign[k] == 1 else -v for k, v in svars.items()]
    out += [v if pos[e][f] < pos[e][g] else -v for (e, f, g), v in ovars.items()]
    return out


def decode(edges, svars, ovars, model):
    val = {abs(l): l > 0 for l in model}
    m = len(edges)
    sign = {k: (1 if val.get(v, False) else -1) for k, v in svars.items()}
    orders = []
    for e in range(m):
        part = [f for f in range(m) if f != e and not (set(edges[e]) & set(edges[f]))]
        before = lambda f, g: val.get(ovars[(e, f, g)], False) if f < g else not val.get(ovars[(e, g, f)], False)
        orders.append(sorted(part, key=lambda f: sum(before(g, f) for g in part if g != f)))
    return sign, orders


def solutions(n, edges, rot, limit=10 ** 9):
    """the solutions of the formula as abstract patterns (sign, orders), each once"""
    from pysat.solvers import Solver
    cnf, svars, ovars = formula_vars(n, edges, rot)
    out = []
    with Solver(name="cadical153", bootstrap_with=cnf.clauses) as s:
        while len(out) < limit and s.solve():
            sign, orders = decode(edges, svars, ovars, s.get_model())
            out.append((sign, orders))
            s.add_clause([-l for l in literals(svars, ovars, sign, orders)])
    return out


# ------------------------------------------------------------------------------------------------
# graphs that have thrackles
# ------------------------------------------------------------------------------------------------
def cycle(p, extra=()):
    return [(i, (i + 1) % p) for i in range(p)] + list(extra)


def with_path(p, k):
    """the cycle of length p with a path of k edges at vertex 0"""
    return cycle(p, [((0 if j == 0 else p + j - 1), p + j) for j in range(k)])


def vertices(edges):
    return max(max(uv) for uv in edges) + 1


def rotation_systems(n, edges):
    """every rotation system of the graph (the first edge at each vertex is kept first)"""
    inc = {u: [e for e, uv in enumerate(edges) if u in uv] for u in range(n)}
    hubs = [u for u in range(n) if len(inc[u]) > 2]
    choices = [[[inc[u][0]] + list(p) for p in itertools.permutations(inc[u][1:])] for u in hubs]
    for combo in itertools.product(*choices):
        yield dict(zip(hubs, combo))


# The 27 graphs of test 1 in Section 3.3 of the paper.
TEST_GRAPHS = [(f"cycle of length {p}", cycle(p)) for p in (5, 6, 7, 8)]
TEST_GRAPHS += [(f"cycle of length {p} with a path of {k} edges at one vertex", with_path(p, k))
                for p, k in ((5, 1), (6, 2), (5, 3), (7, 1), (3, 2), (3, 3), (3, 4))]
TEST_GRAPHS += [
    ("5-cycle with paths of 3 and 1 edges at one vertex", cycle(5, [(0, 5), (5, 6), (6, 7), (0, 8)])),
    ("C3 + pendant at 0 + pendant at 1", cycle(3, [(0, 3), (1, 4)])),
    ("C5 + pendant at 0 + pendant at 1", cycle(5, [(0, 5), (1, 6)])),
    ("C5 + pendant at 0 + pendant at 2", cycle(5, [(0, 5), (2, 6)])),
    ("C6 + pendant at 0 + pendant at 1", cycle(6, [(0, 6), (1, 7)])),
    ("C6 + pendant at 0 + pendant at 3", cycle(6, [(0, 6), (3, 7)])),
    ("C5 + tail 0-5, two pendants at 5", cycle(5, [(0, 5), (5, 6), (5, 7)])),
    ("C5 + tail of 2 at 0 + pendant at 2", cycle(5, [(0, 5), (5, 6), (2, 7)])),
    ("C5 + two pendants at 0 + pendant at 2", cycle(5, [(0, 5), (0, 6), (2, 7)])),
    ("C3 + tail 0-3-4, pendant at 3, pendant at 1", cycle(3, [(0, 3), (3, 4), (3, 5), (1, 6)])),
    ("tree: path 0-1-2-3, pendants at 1 and 2", [(0, 1), (1, 2), (2, 3), (1, 4), (2, 5)]),
    ("tree: path 0..4, pendants at 1 and 3", [(0, 1), (1, 2), (2, 3), (3, 4), (1, 5), (3, 6)]),
    ("tree: path 0..5, pendants at 1, 2, 4", [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (1, 6), (2, 7), (4, 8)]),
    ("C6 + tail of 2 at 0 + pendant at 2", cycle(6, [(0, 6), (6, 7), (2, 8)])),
    ("C5 + pendants at 0, 1 and 3", cycle(5, [(0, 5), (1, 6), (3, 7)])),
    ("C6 + tail 0-6, two pendants at 6", cycle(6, [(0, 6), (6, 7), (6, 8)])),
]


def thrackle_count(edges):
    """number of thrackles of the graph up to orientation-preserving homeomorphism of the sphere,
    vertices labelled; by the enumeration program, which uses none of the conditions"""
    need(ENGINE_COUNT)
    args = [str(x) for uv in edges for x in uv]
    return int(subprocess.run([ENGINE_COUNT] + args, capture_output=True, text=True).stdout)
