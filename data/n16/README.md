# Sixteen vertices

The computation for the 52 figure-eights, dumbbells and theta graphs with 16 vertices and no cycle
of length 4 (5, 26 and 21 of them), each with two rotation systems: 104 formulas of about 430,000
variables and 1.4 million clauses. It is not in the paper.

**Result (28 and 29 November 2026).** None of the 104 formulas has a solution: for each of them
the Lean program `streamcheck`, which builds the formula itself, has accepted the proof of the
solver step by step. So, with Section 2 and Lemmas 3.1 and 3.2 of the paper, which do not depend
on the number of vertices: no graph with at most 16 vertices and more edges than vertices has a
thrackle. The counting of `paper/article/bound15.tex` then gives m ≤ ⌊5(n − 1)/4⌋ for every
thrackleable graph with n ≥ 5 vertices.

How far the answers are checked:

1. Every case has a line with the verdict `VERIFIED(steps)` in one of the logs, and no log has a
   case that was rejected or found satisfiable. `summary_16.txt` is the output of
   `stream_summary.py` over the three logs; it ends with
   `N=16: 104 formulas, without a verified proof: 0`. 98 cases are in `machine1/stream_16.txt`
   and 6 in `machine1/copies_16.txt`; `machine2/stream_16.txt` has none (see "The run" below).
2. By the theorem `no_pattern_of_steps` the verdict says, for its case, that no pattern satisfies
   (T) and (K) as they are stated in `lean/formula/ThrackleFormula/Spec.lean`. So the result for
   16 vertices rests on the same things as the results for 14 and 15 vertices, which the main
   README lists: the proofs of the paper, the formal statement, and Lean.
3. The checker reads no formula file. The file that the solver read is recorded by its SHA-256
   digest (`machine1/stream_16.sha256`, `machine1/copies_16.sha256`; its first 16 digits are in
   the line of the log). For all 104 cases it is the digest in `SHA256SUMS`, that of the file
   that the Lean program and the Python program both write.
4. The checker was tested with wrong proofs (`wrong_proofs_16.txt`).

What is less than for 15 vertices:

- **The proofs are not kept.** The 104 proofs have 524 GB together, the largest 18 GB. Their
  SHA-256 digests are recorded (`machine1/*.sha256`). Nobody can check a proof again without
  solving again. The solver is deterministic, so a second run should give the proof with the
  same digest; this was tried for eight cases of less than a minute (`second_run_16.txt`) and
  for no long case.
- **Each proof was checked once, by one program.** For 15 vertices the certificates were also
  accepted by DRAT-trim and by a second Lean checker that reads the formula files. The result
  for 15 vertices does not rest on those either, but they were two more looks at every answer.
- The paper does not have this result, and `bound15.tex`, which turns it into the bound, was
  written as a conditional statement before the computation. Nobody but AI systems has read
  either.

## How it was done

Differently from 5 to 15 vertices, to save time and memory (`verify_stream.py`, see the main README):

1. The solver (CaDiCaL 1.9.5) writes its proof in the LRAT format itself. There is no DRAT-trim,
   which took more than half of all time for 15 vertices.
2. The Lean program `streamcheck` reads the proof from a pipe while the solver writes it, one step
   at a time. It builds the formula itself and performs every step with the functions of the LRAT
   checker of Lean's standard library (theorem `no_pattern_of_steps`). It needed 0.6 GB of memory
   for a case of minutes and up to 2.2 GB for a case of ten hours or more, where the check of a
   whole proof file needed up to 31 GB for 15 vertices.
3. The proofs are not kept (see above).
4. From 19:55 on 28 November the pipe between solver and checker has room for 1 MiB instead of
   64 kB (see the main README); before that the solvers waited for the checker 12 to 22 % of the
   time. For eight cases that were running, the size was changed while the pipe was in use. The
   checker reads the same bytes either way.

What is different in what the answers rest on is the piece of Lean that takes the proof
(`lean/formula/ThrackleFormula/Stream.lean`, 121 lines, with its own soundness theorem).

## The run

One machine did all of it: 16 processor cores in two groups with unequal memory, on which 12
solvers at a time are as fast together as 6 that run alone, because memory, not the number of
cores, limits it.

- **First run of the driver**, 28 November, 09:57, to 29 November, 20:31: 98 cases, 12 at a time.
  Log: `machine1/stream_16.txt`. It has three head lines: a trial with four cases, the start at
  09:57, and a new start at 10:12, after the work had been divided for a second machine. The
  order of the cases was changed several times as the estimates of their times got better.
- **A second machine** began on 29 November at 11:58 with six cases (so its commit says;
  `machine2/stream_16.txt` has the head line of its run). The first machine left these six to
  it; its log calls them `verified elsewhere`, which here only means "left to the other
  machine". The second machine has pushed no result.
- **Second run of the driver on the first machine ("copies")**, 29 November, 13:57 to 22:51: the
  same six cases, on workers that had become free. Log: `machine1/copies_16.txt`. All six were
  verified there, so the result does not wait for the second machine. If that machine reports
  later, its proofs should have the digests of `machine1/copies_16.sha256`, the solver being
  the same; `stream_summary.py` compares them.

Time: 36.9 hours from the start to the last verdict. The times of the 104 cases (solver
and checker together) add up to 384 hours. 90 cases took ten minutes or more, on
average 4.3 hours; the longest took 14.5 hours (`dumbbell_5_7_5_rot0`), and
`dumbbell_7_7_3_rot0` has the largest proof, 18 GB with 27.6 million added clauses. The other
14 cases took less than two minutes each. Together the 104 proofs add 1.33 billion clauses.

On 29 November, to use the machine better while fewer cases were left, three solver processes
were moved to other processor cores while they ran (one of them with its memory, to the other
group), and for four minutes the checkers were kept to four of their eight processors in a
trial. This changes when a program runs, not what it computes or reads.

## Files

| File | Content |
| --- | --- |
| `SHA256SUMS`, `SIZES` | SHA-256 digests and sizes in bytes of the 104 formulas (2.9 GB). The Lean program (`formula write`) and the Python program (`formulas.py`) write the same 104 files. |
| `formulas_check_16.txt` | `python3 formulas.py -j 2 16`: the formulas written again by the Python program, compared with the digests; with the numbers of variables and clauses of each formula. |
| `graphs_check_16.txt` | `python3 tests/graphs_check.py --max 16`: the 52 graphs come out of the enumeration that does not use the classification; the orbits of rotation systems are as Lemma 3.2 says; the cases defined in Lean are those of the Python program. |
| `summary_16.txt` | `python3 stream_summary.py 16 data/n16/machine1/stream_16.txt data/n16/machine1/copies_16.txt data/n16/machine2/stream_16.txt`: the three logs put together. |
| `machine1/stream_16.txt`, `machine1/stream_16.sha256` | The log of the first run on the first machine, one line per case, and the SHA-256 digests of the formulas and proofs. |
| `machine1/copies_16.txt`, `machine1/copies_16.sha256` | The same for the second run of the driver on the first machine: the six cases that the second machine had begun. |
| `machine2/stream_16.txt`, `machine2/stream_16.sha256` | What the second machine has pushed: the head line of its run. |
| `second_run_16.txt` | Eight cases of less than a minute solved a second time, nine hours after the start of the run (`solve_lrat.py cadical195`): every proof has the SHA-256 digest that the run recorded. |
| `wrong_proofs_16.txt` | `tests/stream_wrong_proofs.py`: a test of the checker. `streamcheck` accepts the proof of `dumbbell_3_3_11_rot0` for that case, and rejects it for the other rotation system and for another graph; it rejects the first half of the proof, the proof without its last step, and the proof with one hint removed or one literal negated. Made with both solvers. |
| `order.txt` | The 104 cases, those first that were expected to take longest (guessed from the times of the neighbouring cases with 15 vertices; the guess was rough). |
| `share_1.txt`, `share_2.txt`, `open.txt`, `machine1/running.txt` | How the work was offered to a second machine while the run went on: the two shares of 28 November, and the last state of the list of open cases (empty) and of the cases being solved (none). |

## To do it again

From the repository root, with Lean (elan) and `uv`:

    cd results/2026-11-27-thrackle-14-vertices/thrackle-verification
    (cd lean/formula && lake build)                                   # about a minute
    lean/formula/.lake/build/bin/formula write out 16                 # 104 formulas, 2.9 GB, 5 minutes
    (cd out && sha256sum -c --quiet ../data/n16/SHA256SUMS)           # no output: the formulas are the same
    cd ../../..
    D=results/2026-11-27-thrackle-14-vertices/thrackle-verification
    SOLVER=cadical195 ORDER=$D/data/n16/order.txt KEEP=0 \
      uv run --locked --extra solver python $D/verify_stream.py $D/out WORKERS $D/out/run 16

`WORKERS` is the number of cases solved at a time; each needs a processor core and up to 3 GB of
memory (the solver 0.6 GB, the checker up to 2.2 GB). `CPUS=0,1,2,...` binds each solver to one
processor. With `ONLY=NAME,NAME,...` only these cases are solved. Without `uv` or PySAT,
`SOLVER=cli python3 $D/verify_stream.py ...` uses the CaDiCaL that comes with Lean (2.1.2); it
was slower on one of three test formulas and equal on two. `KEEP=1` stores the proofs,
compressed with zstd to about half their size (uncompressed they have 524 GB together).

The log is `out/run/stream_16.txt`, one line per case, and must end with
`N=16: 104 formulas, without a verified proof here: 0`. The run can be stopped and started
again; verified cases are skipped. With the same solver the proofs should have the digests
recorded here: `python3 stream_summary.py 16 data/n16/machine1/stream_16.txt
data/n16/machine1/copies_16.txt out/run/stream_16.txt` (from the codebase directory) compares
them and reports a case whose two proofs differ. It compares proofs only between runs of the
same solver; another solver writes another proof.

A case that is rejected (`NOT VERIFIED`) or satisfiable (`SATISFIABLE(solver)`) would be news:
report it, and keep `out/run/n16/NAME.*`.
