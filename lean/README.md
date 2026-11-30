# Lean 4 verification (`lean/formula/` and `lean/lratcheck/`)

Two standalone Lean 4.33.1 developments with **zero external packages** (only Lean's own standard library). The toolchain version is pinned in `lean-toolchain`.

## `formula/`: formal statement, encoder soundness, and checkers

Build (about a minute; most of it is spent on three kernel-evaluation proofs in `SpecCheck.lean`):

```bash
cd lean/formula && lake build
```

| File | Lines | Content |
| --- | ---: | --- |
| `ThrackleFormula/Graphs.lean` | 84 | Graphs with rotation systems (`Inst`), and the figure-eights, dumbbells, and theta graphs with their two rotation systems (`instances N`, 488 cases for `N = 5..16`). |
| `ThrackleFormula/Spec.lean` | 185 | Abstract patterns (`Pattern G`) and conditions `(K1)`, `(K2)`, `(T)` of the paper (`K1`, `K2`, `T`, `Satisfies`). **This is the formal statement to audit against Section 2.** Uses the graph helpers at the head of `Conditions.lean`. |
| `ThrackleFormula/Edges.lean` | 85 | `Pattern.ofEdges`: converts signs and orders on the graph's edges (Definition 2.1) into a `Pattern G`. |
| `ThrackleFormula/Expr.lean`, `IntExpr.lean` | 817 | Boolean expressions with sharing and small integers matching `thrackle/boolexpr.py`, with semantic soundness theorems. |
| `ThrackleFormula/Conditions.lean` | 276 | Generates the Boolean constraints in the exact order of `thrackle/conditions.py`. |
| `ThrackleFormula/Cnf.lean` | 529 | Tseitin clausification matching `thrackle/boolexpr.py`; proves `Cnf.ofStatements_sat` (satisfiability preservation) and `Cnf.ofStatements_noZero` (no literal is `0`). |
| `ThrackleFormula/Correct.lean` | 812 | `statements_ret`: if a pattern satisfies `(K)` and `(T)`, every generated statement evaluates to `true`. |
| `ThrackleFormula/Theorem.lean` | 88 | `formula_sat` (statement `(E)`), `formulaOf_noZero`, `no_pattern_of_unsat`, and `no_pattern_of_lrat`. |
| `ThrackleFormula/Stream.lean` | 121 | Step-by-step LRAT checking wrapper (`Stream.State`, `State.step`, `accepts_sound`, `no_pattern_of_steps`). |
| `Main.lean` | 73 | Executable `formula` (`write` and whole-file `check`). |
| `StreamCheck.lean` | 249 | Executable `streamcheck N NAME PROOF`: streams binary or text LRAT from a file or pipe (`-`) into `State.step`. Parsing and clause-ID renumbering sit outside the soundness TCB. |
| `Cases.lean` | 16 | Executable `cases`: prints the cases of `Graphs.lean` for `tests/graphs_check.py`. |
| `SpecCheck.lean` | 838 | Executable `speccheck` for `tests/spec_check.py`, `tests/spec_check_cases.py`, and `speccheck instances` (verifies all 488 cases for `N = 5..16` are well-formed graphs with valid rotation systems), plus three kernel-checked satisfiability examples (`pentagon_satisfies`, `pentagonTail_satisfies`, `heptagon_satisfies`). |

### Kernel-checked theorems

```lean
theorem formula_sat (G : Inst) (P : Pattern G) (hS : Satisfies P) :
    ∃ τ : Nat → Bool, Cnf.Sat τ (formulaOf G)

theorem formulaOf_noZero (G : Inst) : (formulaOf G).noZero = true

theorem no_pattern_of_lrat (G : Inst) (proof : Array LRAT.IntAction)
    (hc : LRAT.check proof (formulaOf G).toStd = true) (P : Pattern G) : ¬ Satisfies P

theorem no_pattern_of_steps (G : Inst) (proof : List LRAT.IntAction)
    (hc : Stream.accepts (Stream.State.init (formulaOf G).toStd) proof = true)
    (P : Pattern G) : ¬ Satisfies P
```

All four theorems depend solely on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), verified by `#print axioms` during `lake build`, with zero `sorry` and zero `native_decide`.

### Executables

```bash
.lake/build/bin/formula write OUTDIR N ...        # write OUTDIR/nN/NAME.cnf (byte-identical to Python)
.lake/build/bin/formula check N NAME PROOF.lrat   # build formulaOf internally, check whole LRAT proof
.lake/build/bin/streamcheck N NAME PROOF.lrat     # build formulaOf internally, check LRAT step by step (`-` for stdin)
.lake/build/bin/speccheck instances               # verify all 488 graph/rotation instances (N = 5..16)
.lake/build/bin/cases                             # emit Graphs.lean cases for cross-checking against Python
```

`streamcheck` can print `s VERIFIED` (exit `0`) only when `Stream.State.step` returns `Outcome.unsat h`, carrying a kernel-typed proof `h : (formulaOf G).toStd.Unsat`. See [`paper/reviews/track-3c-stream-tcb-audit.md`](../paper/reviews/track-3c-stream-tcb-audit.md) for a line-by-line TCB audit.

## `lratcheck/`: standalone DIMACS + LRAT checker

`lratcheck FORMULA.cnf PROOF.lrat` runs `Std.Tactic.BVDecide.LRAT.check` directly against a DIMACS `.cnf` file and an LRAT proof file (used as an additional check for $n \le 15$). Build takes ~5 seconds:

```bash
cd lean/lratcheck && lake build
.lake/build/bin/lratcheck FORMULA.cnf PROOF.lrat
```

## Note on optional companion Lean proofs

Exploratory Lean formalizations not required for Theorem 1.1 (a Mathlib-based proof of Lemma 2.3 on top of `schoenflies-lean`, a cut-collar formalization of Lemma 2.6, and the converse of `(E)`) are omitted so this repository remains completely self-contained and dependency-free.
