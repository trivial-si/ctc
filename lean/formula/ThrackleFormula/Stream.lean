/-
A check that takes the proof one step at a time.

`LRAT.check` of the library wants the whole proof as one array.  For a large proof that array needs
about five times the size of the proof file in memory.  The library's checker is, inside, a loop over
single steps, and every single step has its own correctness lemma.  Here the same steps are offered
one by one: `State` is the clause set of the library's checker together with the facts that make
the next step sound, `State.step` performs one step with the library's functions, and an `Outcome`
can only say `unsat` when it carries a proof that the formula has no solution.

So a program may read a proof from a file or a pipe, hand each step to `State.step` and forget it.
What the program does besides (reading, parsing, renumbering) cannot make a wrong proof pass: by
`accepts_sound`, whatever list of steps is fed, the answer `unsat` is a theorem about the formula.

`no_pattern_of_steps` is the counterpart of `no_pattern_of_lrat` for this way of checking.
-/
import ThrackleFormula.Theorem

namespace Thrackle
namespace Stream

open Std.Sat Std.Tactic.BVDecide Std.Tactic.BVDecide.LRAT Std.Tactic.BVDecide.LRAT.Internal

/-- The clause set of the library's checker in the middle of a check.  `goal` is what the check is
for; `back` says that the goal follows once the present clause set is known to have no solution. -/
structure State (n : Nat) (goal : Prop) where
  f : DefaultFormula n
  rup : Formula.ReadyForRupAdd f
  rat : Formula.ReadyForRatAdd f
  back : Unsatisfiable (PosFin n) f → goal

/-- The start: the clauses of `cnf`, as the library's checker stores them. -/
def State.init (cnf : CNF Nat) : State (cnf.numLiterals + 1) cnf.Unsat where
  f := CNF.convertLRAT cnf
  rup := CNF.convertLRAT_readyForRupAdd cnf
  rat := CNF.convertLRAT_readyForRatAdd cnf
  back := CNF.unsat_of_convertLRAT_unsat cnf

/-- What one step leads to. -/
inductive Outcome (n : Nat) (goal : Prop) where
  /-- The step was accepted; the check goes on with the new clause set. -/
  | next (s : State n goal)
  /-- The empty clause was derived: the goal holds. -/
  | unsat (h : goal)
  /-- The step was not accepted. -/
  | rejected

/-- One step of a proof, performed with the functions of the library's checker.  A step that the
library's checker does not accept, or whose literals are not variables of the formula, is
`rejected`. -/
def State.step {n : Nat} {goal : Prop} (s : State n goal) (a : IntAction) : Outcome n goal :=
  match intActionToDefaultClauseAction n a with
  | none => .rejected
  | some (.addEmpty _ hints) =>
    match h : Formula.performRupAdd s.f Clause.empty hints with
    | (_, true) => .unsat (s.back (addEmptyCaseSound s.f s.rup hints (by rw [h])))
    | (_, false) => .rejected
  | some (.addRup _ c hints) =>
    match h : Formula.performRupAdd s.f c hints with
    | (f', true) =>
      have e : f' = Formula.insert s.f c := Formula.rupAdd_result s.f c hints f' s.rup h
      .next { f := f'
              rup := e ▸ Formula.readyForRupAdd_insert s.f c s.rup
              rat := e ▸ Formula.readyForRatAdd_insert s.f c s.rat
              back := fun hu =>
                s.back ((liff_unsat _ _ (Formula.rupAdd_sound s.f c hints f' s.rup h)).mpr hu) }
    | (_, false) => .rejected
  | some (.addRat _ c pivot hints ratHints) =>
    if hp : pivot ∈ Clause.toList c then
      match h : Formula.performRatAdd s.f c pivot hints ratHints with
      | (f', true) =>
        have e : f' = Formula.insert s.f c := Formula.ratAdd_result s.f c pivot hints ratHints f' s.rat hp h
        .next { f := f'
                rup := e ▸ Formula.readyForRupAdd_insert s.f c s.rup
                rat := e ▸ Formula.readyForRatAdd_insert s.f c s.rat
                back := fun hu =>
                  s.back ((Formula.ratAdd_sound s.f c pivot hints ratHints f' s.rat hp h).mpr hu) }
      | (_, false) => .rejected
    else .rejected
  | some (.del ids) =>
    .next { f := Formula.delete s.f ids
            rup := Formula.readyForRupAdd_delete s.f ids s.rup
            rat := Formula.readyForRatAdd_delete s.f ids s.rat
            back := fun hu => s.back (limplies_unsat _ _ Formula.limplies_delete hu) }

/-- A whole run: the steps of `proof` one after the other, until one derives the empty clause
(`true`), one is rejected, or the proof ends (`false`). -/
def accepts {n : Nat} {goal : Prop} (s : State n goal) : List IntAction → Bool
  | [] => false
  | a :: rest =>
    match s.step a with
    | .next s' => accepts s' rest
    | .unsat _ => true
    | .rejected => false

/-- Whatever steps are fed to it: a run that ends with `true` proves the goal. -/
theorem accepts_sound {n : Nat} {goal : Prop} (s : State n goal) (proof : List IntAction) :
    accepts s proof = true → goal := by
  induction proof generalizing s with
  | nil => intro h; simp [accepts] at h
  | cons a rest ih =>
    intro h
    unfold accepts at h
    split at h
    · exact ih _ h
    · assumption
    · simp at h

end Stream

open Std.Tactic.BVDecide in
/-- If the steps of some proof, taken one at a time, are all accepted and lead to the empty clause
for the formula of `G`, no abstract pattern on `G` satisfies (K) and (T). -/
theorem no_pattern_of_steps (G : Inst) (proof : List LRAT.IntAction)
    (hc : Stream.accepts (Stream.State.init (formulaOf G).toStd) proof = true) (P : Pattern G) :
    ¬ Satisfies P :=
  no_pattern_of_unsat G (Stream.accepts_sound _ proof hc) P

end Thrackle

#print axioms Thrackle.no_pattern_of_steps
