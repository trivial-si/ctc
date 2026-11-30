/-
The result.

`formulaOf G` is the formula that the program writes for the graph `G` with its rotation system:
the same text, byte for byte, as the formula of `thrackle/formula.py`.

`formula_sat` is statement (E) of the paper: an abstract pattern that satisfies (K) and (T), as
stated in `Spec.lean`, gives a solution of `formulaOf G`.

`no_pattern_of_lrat`: if the LRAT checker of the library accepts a proof for `formulaOf G`, then no
abstract pattern on `G` satisfies (K) and (T).
-/
import ThrackleFormula.Correct
import ThrackleFormula.Cnf
import Std.Tactic.BVDecide.LRAT.Checker

namespace Thrackle

open Std.Sat Std.Tactic.BVDecide

/-- The formula of the graph `G` with its rotation system. -/
def formulaOf (G : Inst) : Cnf := Cnf.ofStatements ((statements G) Table.initial).1

/-- Statement (E) of the paper. -/
theorem formula_sat (G : Inst) (P : Pattern G) (hS : Satisfies P) : ∃ τ : Nat → Bool, Cnf.Sat τ (formulaOf G) :=
  ⟨_, Cnf.ofStatements_sat (assign P (colours P)) _ (statements_ret P hS Table.initial)⟩

namespace Cnf

/-- The formula as the LRAT checker of the library takes it: the variable `v` of the file becomes `v - 1`. -/
def toStd (c : Cnf) : CNF Nat :=
  { clauses := c.clauses.map (fun cl => cl.map (fun l => (l.natAbs - 1, decide (l > 0)))) }

/-- No literal is 0. -/
def noZero (c : Cnf) : Bool := c.clauses.all (fun cl => cl.all (fun l => l != 0))

theorem toStd_sat (c : Cnf) (τ : Nat → Bool) (hz : c.noZero = true) (h : Sat τ c) :
    c.toStd.eval (fun i => τ (i + 1)) = true := by
  unfold CNF.eval toStd
  simp only [Array.all_map, Array.all_eq_true_iff_forall_mem, Function.comp]
  intro cl hcl
  have hcz : cl.all (fun l => l != 0) = true := by
    unfold noZero at hz
    exact Array.all_eq_true_iff_forall_mem.mp hz cl hcl
  have hv := h cl hcl
  unfold clauseVal at hv
  obtain ⟨l, hl, hlv⟩ := List.any_eq_true.mp hv
  have hl0 : l ≠ 0 := by simpa using List.all_eq_true.mp hcz l hl
  unfold CNF.Clause.eval
  rw [List.any_map, List.any_eq_true]
  refine ⟨l, hl, ?_⟩
  have hn : l.natAbs - 1 + 1 = l.natAbs := by omega
  simp only [Function.comp, hn]
  unfold litVal at hlv
  by_cases hp : l > 0
  · simpa [hp] using hlv
  · simpa [hp] using hlv

end Cnf

/-- No literal of `formulaOf G` is 0. -/
theorem formulaOf_noZero (G : Inst) : (formulaOf G).noZero = true := by
  unfold Cnf.noZero formulaOf
  rw [Array.all_eq_true_iff_forall_mem]
  intro cl hcl
  rw [List.all_eq_true]
  intro l hl
  exact bne_iff_ne.mpr (Cnf.ofStatements_noZero _ cl hcl l hl)

/-- If the formula of `G` has no solution, no abstract pattern on `G` satisfies (K) and (T). -/
theorem no_pattern_of_unsat (G : Inst) (hu : (formulaOf G).toStd.Unsat) (P : Pattern G) : ¬ Satisfies P := by
  intro hS
  obtain ⟨τ, hτ⟩ := formula_sat G P hS
  have h1 := Cnf.toStd_sat _ τ (formulaOf_noZero G) hτ
  rw [hu] at h1
  exact Bool.false_ne_true h1

/-- If the LRAT checker of the library accepts a proof for the formula of `G`, no abstract pattern on
`G` satisfies (K) and (T). -/
theorem no_pattern_of_lrat (G : Inst) (proof : Array LRAT.IntAction)
    (hc : LRAT.check proof (formulaOf G).toStd = true) (P : Pattern G) : ¬ Satisfies P :=
  no_pattern_of_unsat G (LRAT.check_sound proof _ hc) P

end Thrackle

#print axioms Thrackle.formula_sat
#print axioms Thrackle.formulaOf_noZero
#print axioms Thrackle.no_pattern_of_lrat
