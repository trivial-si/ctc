"""A test of the test: `streamcheck` must reject proofs that are wrong.

    python3 tests/stream_wrong_proofs.py FORMULADIR N NAME OTHER WORKDIR

NAME is a case with N vertices whose formula is solved here once, with the proof written to a file
in WORKDIR (some tens of MB for a small case).  Then `streamcheck` is asked seven times:

    1. the proof, for the case NAME itself                        must be accepted
    2. the proof, for the same graph with the other rotation      must be rejected
    3. the proof, for the case OTHER (another graph)              must be rejected
    4. the first half of the proof                                must be rejected
    5. the proof without its last step                            must be rejected
    6. the proof with one hint removed from a step in the middle  must be rejected
    7. the proof with one literal of a clause in the middle
       replaced by its negation                                   must be rejected

"Rejected" is every answer other than `s VERIFIED` with exit code 0.  In 6 and 7 the changed step is
the first step past the middle of the file that adds a clause with at least two literals and at
least two hints.

Settings, as for verify_stream.py: SOLVER (`cli`, the default, or `cadical195`, `cadical300`),
CADICAL, STREAMCHECK.  With `cadical195` or `cadical300` the solver gets the formula through its
programming interface and `streamcheck` is called with `api`, as in the run for 16 vertices.

Exit code 0 if all seven answers are as they must be.
"""
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, HERE)
from verify_stream import CADICAL, SOLVER, STREAMCHECK      # noqa: E402

ACCEPTED = "s VERIFIED"


def number(buf, i):
    """A number in the variable-length code of the binary LRAT format; returns it and the next index."""
    value, shift = 0, 0
    while True:
        b = buf[i]
        i += 1
        value |= (b & 0x7F) << shift
        if not b & 0x80:
            return value, i
        shift += 7


def steps(buf):
    """The steps of a binary LRAT proof: (start, end, kind, starts of the literals, starts of the hints)."""
    i, n = 0, len(buf)
    while i < n:
        start, kind = i, buf[i]
        i += 1
        lits, hints = [], []
        if kind == 0x61:                    # 'a': number of the clause, literals, 0, hints, 0
            _, i = number(buf, i)
            for group in (lits, hints):
                while True:
                    j = i
                    value, i = number(buf, i)
                    if value == 0:
                        break
                    group.append(j)
        elif kind == 0x64:                  # 'd': numbers of clauses, 0
            while True:
                value, i = number(buf, i)
                if value == 0:
                    break
        else:
            raise ValueError(f"byte {start} of the proof is not the beginning of a step")
        yield start, i, chr(kind), lits, hints


def variants(proof):
    """The four changed proofs, as (description, bytes)."""
    half = len(proof) // 2
    last = None
    middle = None
    for start, end, kind, lits, hints in steps(proof):
        if kind == "a":
            last = (start, end)
            if middle is None and start >= half and len(lits) >= 2 and len(hints) >= 2:
                middle = (start, end, lits, hints)
    start, end, lits, hints = middle
    # one hint removed: the bytes of the last hint of the step
    no_hint = proof[:hints[-1]] + proof[end - 1:]
    # one literal negated: literals are coded as 2 * variable + (1 if negated), lowest bits first
    flipped = bytearray(proof)
    flipped[lits[0]] ^= 1
    return [
        ("the first half of the proof", proof[:half]),
        ("the proof without its last step", proof[:last[0]] + proof[last[1]:]),
        (f"one hint removed from the step at byte {start}", no_hint),
        (f"one literal negated in the clause of the step at byte {start}", bytes(flipped)),
    ]


def ask(N, name, path, numbering):
    r = subprocess.run([STREAMCHECK, str(N), name, path] + numbering, capture_output=True, text=True)
    lines = [l for l in (r.stdout + r.stderr).splitlines() if l.strip()]
    accepted = r.returncode == 0 and any(l.startswith(ACCEPTED) for l in lines)
    reason = ""
    if not accepted:
        told = [l for l in lines if not l.startswith("c n") and "proof read step by step" not in l
                and not l.startswith("c formula") and not l.startswith("s ")]
        reason = told[-1].removeprefix("c ").strip() if told else f"exit code {r.returncode}"
    return accepted, reason


def main():
    fdir, N, name, other, work = sys.argv[1:6]
    os.makedirs(work, exist_ok=True)
    cnf = os.path.join(fdir, f"n{N}", name + ".cnf")
    proof_path = os.path.join(work, name + ".lrat")
    if SOLVER == "cli":
        code = subprocess.run([CADICAL, "--lrat", "-q", cnf, proof_path], stdout=subprocess.DEVNULL).returncode
        numbering, solver = [], subprocess.run([CADICAL, "--version"], capture_output=True, text=True).stdout.strip()
        solver = f"CaDiCaL {solver}, formula from the file"
    else:
        code = subprocess.run([sys.executable, os.path.join(HERE, "solve_lrat.py"), SOLVER, cnf, proof_path],
                              stdout=subprocess.DEVNULL).returncode
        numbering, solver = ["api"], f"{SOLVER} of PySAT, formula through the programming interface"
    if code != 20:
        sys.exit(f"the solver did not answer 'no solution' for {name} (exit code {code})")
    proof = open(proof_path, "rb").read()
    rot = name[-1]
    twin = name[:-1] + ("1" if rot == "0" else "0")
    print(f"N={N}, case {name}, proof of {len(proof)} bytes ({solver})")
    tests = [(f"the proof, for {name}", name, proof_path, True),
             (f"the proof, for {twin}", twin, proof_path, False),
             (f"the proof, for {other}", other, proof_path, False)]
    for k, (what, data) in enumerate(variants(proof)):
        path = os.path.join(work, f"{name}.wrong{k + 1}.lrat")
        with open(path, "wb") as f:
            f.write(data)
        tests.append((f"{what}, for {name}", name, path, False))
    bad = 0
    for what, case, path, want in tests:
        accepted, reason = ask(N, case, path, numbering)
        ok = accepted == want
        bad += not ok
        answer = "accepted" if accepted else f"rejected ({reason})"
        print(f"  {'as it must be' if ok else 'WRONG ANSWER '}  {what}: {answer}")
    for k in range(4):
        os.remove(os.path.join(work, f"{name}.wrong{k + 1}.lrat"))
    os.remove(proof_path)
    print(f"{len(tests)} questions, answers that are not as they must be: {bad}")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
