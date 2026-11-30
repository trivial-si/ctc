"""The formula Phi(G, rho): it has a solution if and only if there is an abstract pattern on G with
rotation system rho that satisfies conditions (T) and (K)."""
import hashlib
from . import boolexpr
from .conditions import orders_and_cuts, triangles


def formula(n, edges, rot):
    """Returns the CNF object (cnf.nv variables, cnf.clauses) and the unknowns S, O of conditions.py."""
    for u in range(n):              # every vertex of degree above 2 needs its rotation
        at = [i for i, e in enumerate(edges) if u in e]
        assert len(at) <= 2 or (u in rot and sorted(rot[u]) == at), f"no rotation, or a wrong one, at vertex {u}"
    boolexpr.reset()
    S, O, cuts = orders_and_cuts(n, edges, rot)
    tri = triangles(n, edges, rot, S, O)
    cnf = boolexpr.CNF()
    for c in cuts: cnf.assert_true(c)
    for c in tri: cnf.assert_true(c)
    return cnf, S, O


def dimacs(cnf):
    """The formula as the text of a DIMACS file."""
    lines = [f"p cnf {cnf.nv} {len(cnf.clauses)}\n"]
    lines += [" ".join(map(str, c)) + " 0\n" for c in cnf.clauses]
    return "".join(lines)


def sha256_of_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()
