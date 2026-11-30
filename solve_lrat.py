#!/usr/bin/env python3
"""Solve one formula with a CaDiCaL of PySAT and let it write its proof in the LRAT format.

usage:  python3 solve_lrat.py cadical195|cadical300 FORMULA.cnf PROOF      (needs python-sat)

PROOF is a file or a named pipe (mkfifo).  Exit status: 20 if the formula has no solution, 10
if it has one (then the solution is printed in a line that begins with "v").

PySAT hands the formula to the solver clause by clause.  A solver that is fed in this way numbers
the clauses of the formula and the clauses it derives in one row, so the proof has to be read with
`streamcheck N NAME PROOF api` (see `Numbering` in lean/formula/StreamCheck.lean).
"""
import ctypes, fcntl, os, sys
from pysat.formula import CNF
from pysat import solvers

if len(sys.argv) != 4: sys.exit(__doc__)
name, cnf_path, proof_path = sys.argv[1:]
cls, trace = {"cadical195": (solvers.Cadical195, solvers.pysolvers.cadical195_tracepr),
              "cadical300": (solvers.Cadical300, solvers.pysolvers.cadical300_tracepr)}[name]
cnf = CNF(from_file=cnf_path)
s = cls()
s.configure({"lrat": 1})            # before the proof file is attached: this chooses its format
# PySAT wants a file that is open for reading and writing; for a named pipe this is possible
# without buffering on the side of Python
s.prfile = open(proof_path, "r+b", buffering=0) if os.path.exists(proof_path) else open(proof_path, "w+b")
# A pipe with more room than the usual 64 kB.  `streamcheck` takes the proof in pieces of 1 MiB and
# works on each piece for some tenths of a second without reading; with the usual pipe the solver
# then waits (measured for 16 vertices: 12 to 22 % of the time of a solver that writes 0.5 MB/s).
for size in (1 << 20, 1 << 19, 1 << 18):
    try:
        fcntl.fcntl(s.prfile.fileno(), fcntl.F_SETPIPE_SZ, size)
        break
    except (OSError, AttributeError):          # not a pipe, or the system does not allow this size
        pass
trace(s.cadical, s.prfile)
s.append_formula(cnf.clauses)
del cnf                              # the solver has its own copy
answer = s.solve()
# the solver writes through a buffered C stream that PySAT never flushes
ctypes.CDLL(None).fflush(None)
if answer:
    print("s SATISFIABLE\nv " + " ".join(map(str, s.get_model())) + " 0", flush=True)
else:
    print("s UNSATISFIABLE", flush=True)
os._exit(10 if answer else 20)
