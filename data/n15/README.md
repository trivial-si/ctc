# Fifteen vertices

The computation of the paper, repeated for the 44 figure-eights, dumbbells and theta graphs with 15
vertices and no cycle of length 4, each with two rotation systems: 88 formulas. It is not in the
paper, which stops at 14 vertices.

**Result (27 and 28 November 2026).** None of the 88 formulas has a solution, and all 88
certificates are accepted by the Lean program that builds each formula itself. So, with Section 2
and Lemmas 3.1 and 3.2 of the paper, which do not depend on the number of vertices: no graph with
at most 15 vertices and more edges than vertices has a thrackle. The counting of
`paper/article/bound15.tex` then gives m ≤ ⌊117(n − 1)/92⌋ for every thrackleable graph with
n ≥ 5 vertices.

How far the answers are checked:

1. The solver (CaDiCaL 1.9.5) reports no solution for all 88 formulas.
2. DRAT-trim accepts all 88 certificates.
3. The Lean checker `lean/lratcheck` accepts all 88 rewritten certificates for the formula files.
   (`sweep_15_proofs.txt` ends with `N=15: 44 graphs, 88 formulas, answers without a verified
   proof: 0`.)
4. The formula files are those of the Python program of this repository
   (`formulas_check_15.txt`), and the Lean program `formula write` writes the same 88 files
   (`data/lean_formulas_check.txt`).
5. `formula check`, which builds the formula with the Lean function of the theorem and reads no
   formula file, accepts all 88 certificates (28 November). Its log `lean_check_15.txt` has 88
   lines with the verdict `VERIFIED(formulaOf)` and ends with `N=15: 88 formulas, without a
   verified proof: 0`.

Step 5 is the one on which the result rests. By the theorem `no_pattern_of_lrat` it says, for each
of the 88 cases, that no pattern satisfies (T) and (K) as they are stated in
`lean/formula/ThrackleFormula/Spec.lean`. So the result for 15 vertices rests on the same things as
the result for 14 vertices, which the main README lists: the proofs of the paper, the formal
statement, and Lean. Steps 1 to 4 are the record of how the certificates were made; the conclusion
no longer depends on the formula files, on the parser that reads them in `lean/lratcheck`, or on
the comparison of the files.

| File | Content |
| --- | --- |
| `sweep_15_proofs.txt` | The log of the run, one line per formula, as in `data/logs`. The run was started on 26 November at 22:40 and started again on 27 November at 7:21 with other settings; hence two head lines. `proof file reused`: the certificate had been written before the restart. `Lean check postponed`: for a rewritten certificate of more than 1.5 GB the Lean check was made after all other work; its line `[postponed Lean check, ...]` follows further down. |
| `SHA256SUMS`, `SIZES` | SHA-256 digests and sizes in bytes of the 88 formulas (1.8 GB) and the 88 certificates (30 GB). |
| `formulas_check_15.txt` | `python3 formulas.py -j 6 15`: the formulas written again by the published Python program, compared with the digests. |
| `graphs_check_15.txt` | `python3 tests/graphs_check.py --max 15`: the 44 graphs come out of the enumeration that does not use the classification; the orbits of rotation systems are as Lemma 3.2 says; the cases defined in Lean are those of the Python program. |
| `lean_check_15.txt` | The log of `lean_check.py` for 15 vertices (step 5), one line per formula, with the first 16 digits of the digests of formula file and certificate. The run was made in three parts (settings `ONLY` and `LRAT_DIR` of the program); the file has the 88 lines of the three parts, and its last two lines come from a final run on this file, which found all 88 verified and nothing left to do. `LRAT file of an earlier replay`: for 25 large certificates the rewritten form that DRAT-trim had written for step 3 was used again; for the other 63 DRAT-trim ran again (`replay`). The program was the one built from `lean/formula` as it is here. |
| `wrong_certificates_15.txt` | A test of step 5: `formula check` rejects the certificate of the same graph with the other rotation system, and the certificate of another graph, and accepts the certificate of the case itself. |

Cost: 53 hours of solving for 80 of the formulas (the times of the other 8 were not recorded), 74
hours of DRAT-trim, 4 hours of the Lean checker; 14 hours of elapsed time after the restart, with
ten jobs at a time on the machine of the paper. Step 5 took 9 more hours of elapsed time: 27 hours
of DRAT-trim for the 63 certificates that were rewritten again, and less than 5 hours for the 88
Lean checks.

Sizes, in the units of the logs (1 MB = 2^20 bytes, 1 GB = 2^30 bytes): the largest certificate
has 864 MB, and its rewritten form 6465 MB. The Lean checker needs about five times the size of
the rewritten certificate in memory. Measured for `dumbbell_7_7_2_rot1` on 28 November: at most
22.1 GB of resident memory for a rewritten certificate of 4.5 GB, a factor of 4.9 (for 14 vertices
the factor was 5.1). So the largest check needs about 31 GB.

To do it again: `python3 verify.py 15 WORKERS out/n15`, then
`python3 lean_check.py out WORKERS out/leancheck 15` (see the main README).
