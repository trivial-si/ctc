# The first certificate checker

`drat-trim.c` is an unmodified copy of DRAT-trim by Marijn Heule and Nathan Wetzler (the version
dated 21 April 2024; MIT licence, see the head of the file; upstream:
https://github.com/marijnheule/drat-trim).

    SHA-256  d834b649f437e091597f5347f259b9f681087f89ca0844d0cee250a1a1a0c2ee  drat-trim.c

Build it with

    cc -O2 -o tools/drat-trim tools/drat-trim.c

`verify.py` calls it as `drat-trim FORMULA.cnf PROOF.drup -U -i -L PROOF.lrat -t 2000000`:
`-U` admits only steps that follow by unit propagation, `-i` reads the binary proof format,
`-L` writes the proof again in the LRAT format for the second checker (`lean/lratcheck`), and `-t`
raises the built-in time limit.

Nothing in the result depends on this program being correct: its output is checked again by the
Lean checker. It is needed because it produces the LRAT proof.
