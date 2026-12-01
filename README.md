# Conway's thrackle conjecture: an upper bound of $5n/4$

[![Verification CI](https://github.com/trivial-si/ctc/actions/workflows/ci.yml/badge.svg)](https://github.com/trivial-si/ctc/actions/workflows/ci.yml)

Standalone reproducibility repository for the paper:

> **Conway's thrackle conjecture: an upper bound of $5n/4$**  
> Ivan Filković ([trivial.si](https://trivial.si))

- **Full paper:** [`paper/article/thrackles.pdf`](paper/article/thrackles.pdf) (source: [`paper/article/thrackles.tex`](paper/article/thrackles.tex))
- **Three-page summary:** [`paper/short/thrackles-short.pdf`](paper/short/thrackles-short.pdf) (source: [`paper/short/thrackles-short.tex`](paper/short/thrackles-short.tex))
- **Streaming TCB forensic audit:** [`paper/reviews/track-3c-stream-tcb-audit.md`](paper/reviews/track-3c-stream-tcb-audit.md)

## Main results

1. **Theorem 1.1 (computer-assisted):** No graph with at most $16$ vertices and more edges than vertices is thrackleable (`244` minimal $C_4$-free graphs / `488` rotation-system cases for $5 \le n \le 16$; `250/488` overall and `50/104` at $n = 16$ are independently ruled out without computation by the mod-$2$ parity lemmas of Lovász, Pach, and Szegedy 1997, Lemmas 2.1(ii), 2.2, and 2.3 — recast in Lemma 3.3).
2. **Theorem 1.2 (computer-assisted):** Every thrackleable graph with $n \ge 5$ vertices and $m$ edges satisfies
   $$m \le \left\lfloor \frac{5(n-1)}{4} \right\rfloor,$$
   and if bipartite with $n \ge 10$, then $m \le \lfloor 5(n-2)/4 \rfloor$.
3. **Proposition 4.5 (sharpness):** The asymptotic constant $5/4$ is exact for the $16$-vertex threshold `(H16)` and cellular-embedding properties alone, witnessed by the stretched all-decagon hexagonal lattice.

## How the verification works

Neither the SAT solver, nor `drat-trim`, nor the Python formula writer has to be trusted:

1. **Formal specification & encoder soundness in Lean 4** ([`lean/formula/`](lean/formula/), ~4,182 lines, zero external packages beyond Lean 4.33.1): defines abstract crossing patterns, conditions `(T)` and `(K)`, all `488` cases for $5 \le n \le 16$, and proves `Thrackle.formula_sat` (statement `(E)`) and `Thrackle.formulaOf_noZero` (no zero literals) using only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
2. **Whole-file LRAT verification ($5 \le n \le 15$, 384 cases):** CaDiCaL 1.9.5 refutes each formula, `drat-trim` checks and rewrites the DRAT proof into LRAT, and Lean's compiled checker (`formula check`, theorem `Thrackle.no_pattern_of_lrat`) builds `formulaOf` internally and verifies the LRAT proof against it.
3. **Streaming LRAT verification ($n = 16$, 104 cases):** CaDiCaL 1.9.5 emits LRAT directly over a pipe into Lean's compiled streaming checker (`streamcheck`, [`Stream.lean`](lean/formula/ThrackleFormula/Stream.lean), theorem `Thrackle.no_pattern_of_steps`), keeping peak RAM at 0.6–2.2 GB across 524 GiB of streamed proofs (`1.33` billion added clauses).

All `488` cases are certified: `296` in [`data/lean_check/`](data/lean_check/) ($5 \le n \le 14$), `88` in [`data/n15/lean_check_15.txt`](data/n15/lean_check_15.txt) ($n = 15$), and `104` in [`data/n16/summary_16.txt`](data/n16/summary_16.txt) ($n = 16$, `N=16: 104 formulas, without a verified proof: 0`).

## Quick reproduction

### Prerequisites

- **Linux** (drivers use `/proc/meminfo`, pipes, and file locks)
- **Lean 4.33.1** via [elan](https://github.com/leanprover/elan) (automatically selects the pinned version in `lean/formula/lean-toolchain`; Lean 4.33.1 also bundles a `cadical` 2.1.2 binary used by default by `verify_stream.py`)
- **Python 3.10+** (standard library is enough for Lean builds, formula digests, graph enumeration, parity checks, and streaming runs with Lean's bundled CaDiCaL; install `requirements.txt` for `networkx` and PySAT's `cadical195`):
  ```bash
  pip install -r requirements.txt
  ```

### Tiered `Makefile` commands

| Command | Time / RAM | What it verifies |
| --- | --- | --- |
| `make quick` | ~2–3 min / <1 GB | Builds `lean/formula` and `lean/lratcheck`; checks `#print axioms` (standard axioms only, no `sorry`); runs `speccheck instances` (`488` cases, `0` problems); checks graph enumeration through $n=16$ (`graphs_check.py --max 16`), Lemma 3.3 parity counts (`parity_check_16.py`), Prop. 4.5 sharpness (`sharpness_check_16.py`), recorded $n=16$ logs (`stream_summary.py`), formula digests for $n=5..9$; runs live SAT + Lean `streamcheck` end-to-end on all 48 cases for $n=5..9$ plus negative proof-corruption tests (`stream_wrong_proofs.py`). |
| `make formulas` | ~15 min | Regenerates all 488 CNFs ($n=5..16$) with Python and compares SHA-256 digests against `data/` manifests. |
| `make verify N=12 WORKERS=4` | ~15 min (4 cores) | Writes formulas with Lean `formula write` and runs streaming SAT + Lean `streamcheck` for any vertex count `N` (add `ONLY=tag1,tag2` for individual cases; default solver is Lean's bundled CaDiCaL 2.1.2, or pass `SOLVER=cadical195`). |
| `make verify-n16-40 WORKERS=4` | ~138 core-h | Independently solves and Lean-verifies just the **40** distinct non-parity-excluded $n=16$ cases sufficient by Lemmas 3.2 and 3.3 (`138.2` core-h / `191 GiB` in the recorded run). |
| `make paper` | ~10 s | Recompiles [`paper/article/thrackles.pdf`](paper/article/thrackles.pdf) and [`paper/short/thrackles-short.pdf`](paper/short/thrackles-short.pdf) with `pdflatex` (`make figures` regenerates `fig4` and `fig5` via `figs.py` + `rsvg-convert`). |

### Step-by-step manual checks (without `make`)

```bash
# 1. Build standalone Lean formalization and verify axioms (zero external packages)
(cd lean/formula && lake build)
(cd lean/lratcheck && lake build)

# 2. Check all 488 Lean graph/rotation instances (expected: INSTANCES 488 with a problem 0)
lean/formula/.lake/build/bin/speccheck instances

# 3. Verify independent graph enumeration & orbits through n=16, parity lemma, and 5/4 sharpness
python3 tests/graphs_check.py --max 16
python3 tests/parity_check_16.py
python3 tests/sharpness_check_16.py

# 4. Verify the recorded n=16 summary against data/n16/SHA256SUMS
python3 stream_summary.py 16 \
  data/n16/machine1/stream_16.txt \
  data/n16/machine1/copies_16.txt \
  data/n16/machine2/stream_16.txt

# 5. Live end-to-end solve + Lean streamcheck on a chosen N (e.g. N=10, 28 cases, ~1 min)
lean/formula/.lake/build/bin/formula write out 10
KEEP=0 python3 verify_stream.py out 4 out/run 10
```

## Compute summary by vertex count

| $n$ | Graphs (W / D / $\Theta$) | Formulas | Parity-excluded (Lem. 3.3) | Certificate pipeline | Core-hours | Proof size |
| ---: | --- | ---: | ---: | --- | ---: | --- |
| 5–11 | 57 (10 / 19 / 28) | 114 | 66 | DRAT → `drat-trim` → `formula check` | 0.3 h | 0.5 GB |
| 12 | 24 (3 / 10 / 11) | 48 | 26 | DRAT → `drat-trim` → `formula check` | 1.0 h | 1.0 GB |
| 13 | 30 (4 / 13 / 13) | 60 | 29 | DRAT → `drat-trim` → `formula check` | 5.6 h | 3.3 GB |
| 14 | 37 (4 / 17 / 16) | 74 | 38 | DRAT → `drat-trim` → `formula check` | 25 h | 9.4 GB |
| 15 | 44 (5 / 21 / 18) | 88 | 41 | DRAT → `drat-trim` → `formula check` | 131 h | 31.8 GB |
| 16 | 52 (5 / 26 / 21) | 104 | 50 | Direct LRAT → `streamcheck` | 383.7 h | 524 GiB (streamed) |
| **Total** | **244 (31 / 106 / 107)** | **488** | **250** | — | **~547 h** | **46 GB archived ($n \le 15$)** |

## What has to be trusted (TCB)

Theorem 1.1 rests on three items:

1. **The paper's mathematical proofs:** Proposition 2.7 (`(T)` and `(K)` hold for every thrackle) and Lemmas 3.1–3.2 (reduction to the `244` graphs and `488` rotation-system cases), plus standard facts cited from Diestel, Lovász–Pach–Szegedy (1997), and Mohar–Thomassen (2001).
2. **The ~450-line Lean formal statement, streaming wrapper & driver glue:** [`Spec.lean`](lean/formula/ThrackleFormula/Spec.lean) (185 lines), [`Graphs.lean`](lean/formula/ThrackleFormula/Graphs.lean) (84 lines), [`Edges.lean`](lean/formula/ThrackleFormula/Edges.lean) (85 lines), the graph helpers in [`Conditions.lean`](lean/formula/ThrackleFormula/Conditions.lean), [`Theorem.lean`](lean/formula/ThrackleFormula/Theorem.lean) (88 lines), [`Stream.lean`](lean/formula/ThrackleFormula/Stream.lean) (121 lines), and the brief case-lookup, state-initialization, and verdict-reporting glue in [`Main.lean`](lean/formula/Main.lean) and [`StreamCheck.lean`](lean/formula/StreamCheck.lean). The LRAT parser and clause-ID renumbering in [`StreamCheck.lean`](lean/formula/StreamCheck.lean) lie **outside** the soundness TCB (see [`paper/reviews/track-3c-stream-tcb-audit.md`](paper/reviews/track-3c-stream-tcb-audit.md)).
3. **Lean 4.33.1 and verification logs:** Lean's kernel (standard axioms only), compiler/runtime, and completeness of the verification logs covering all `488` cases.

**Not trusted:** CaDiCaL, `drat-trim`, PySAT, the Python formula encoder, disk `.cnf` files, and LRAT parsing/renumbering.

## Archived certificates & companion research

- **46 GB $n \le 15$ DRAT (`.drup`) archive:** Too large for Git; archived on Zenodo ([doi:10.5281/zenodo.24712139](https://doi.org/10.5281/zenodo.24712139)). SHA-256 manifests (`data/SHA256SUMS`, `data/n15/SHA256SUMS`) and `lean_check.py` (which rewrites `.drup` to LRAT via `drat-trim` before invoking `lean/formula`) allow re-verifying any archived certificate directly with `lean/formula`.
- **Optional companion formalizations (not needed for Theorem 1.1):** Exploratory Lean formalizations not required for Theorem 1.1 (a Mathlib-based proof of Lemma 2.3 on top of `schoenflies-lean`, a cut-collar formalization of Lemma 2.6, and the converse of `(E)`) are omitted so this reproducibility repository stays lightweight (~3.5 MB) and 100% standalone-buildable with zero external Lean packages.

## Repository contents

```text
paper/article/      Full manuscript (thrackles.tex, thrackles.pdf, figures/)
paper/short/        Three-page summary (thrackles-short.tex, thrackles-short.pdf)
paper/reviews/      Forensic streaming TCB audit (track-3c-stream-tcb-audit.md)
lean/formula/       Standalone Lean 4.33.1 specification, encoder soundness, checkers, speccheck
lean/lratcheck/     Standalone Lean 4.33.1 whole-file LRAT checker for DIMACS CNFs
thrackle/           Reference Python CNF encoder (byte-identical to lean/formula)
formulas.py         Regenerate CNFs and compare against recorded SHA-256 digests
verify.py           Solve + DRAT-trim + lratcheck driver (n <= 15)
lean_check.py       Re-check archived certificates against Lean formulaOf (n <= 15)
verify_stream.py    Direct CaDiCaL LRAT -> Lean streamcheck driver (n <= 16)
solve_lrat.py       PySAT CaDiCaL 1.9.5/3.0.0 LRAT pipe helper
stream_summary.py   Aggregate multi-machine streamcheck logs and verify digests
tools/drat-trim.c   Unmodified DRAT-trim source (MIT license)
data/               Recorded logs, SHA-256 manifests, sizes, and test records (n=5..16)
tests/              Encoder, spec, graph-enumeration, wrong-proof, parity, and sharpness tests
```

## Acknowledgements & licensing

The author gratefully acknowledges the AI systems Astra (OpenAI), Fable (Anthropic), and Neon (Google) for extensive assistance throughout this project, including problem exploration, formula-encoder and streaming-checker engineering, Lean 4 proof development, discharging and sharpness derivations, adversarial refereeing, literature cross-checking, and manuscript drafting. The author takes full responsibility for the mathematical statements, proofs, formal specification, and verification records.

- **Code, Lean proofs, scripts, and data:** licensed under the **MIT License** ([`LICENSE`](LICENSE)). `tools/drat-trim.c` retains its upstream MIT license.
- **Manuscript and figures (`paper/`):** licensed under **CC-BY-4.0** ([`paper/LICENSE`](paper/LICENSE)).
