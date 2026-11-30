/-
How a pattern in the sense of Definition 2.1 becomes a `Pattern`.

The functions `sgn` and `lt` of a `Pattern G` take arbitrary numbers, and the axioms of `Pattern G`
are asked whenever `G.indep` holds.  That also happens for some numbers that are not edges of `G`:
a number `e ≥ G.m` is read as an edge from 0 to 0, so `G.indep e f` holds for it and every edge `f`
without an end at the vertex 0.  Definition 2.1 only speaks of edges.

`Pattern.ofEdges` closes this gap.  It takes signs and orders whose properties are known for the
edges of `G` only, which is what a thrackle provides, and gives a `Pattern G` that has these values
on the edges; where a number is not an edge it compares the numbers.  The conditions of `Spec.lean`
look at the pattern on edges only: in (K2) and (T) all edges are below `G.m` by hypothesis, and in
(K1) they are taken from the rotation at a vertex.
-/
import ThrackleFormula.Spec

namespace Thrackle

variable {G : Inst}

/-- The pattern with the given signs and orders on the edges of `G`. -/
def Pattern.ofEdges (sgn : Nat → Nat → Int) (lt : Nat → Nat → Nat → Bool)
    (sgn_val : ∀ e f, e < G.m → f < G.m → G.indep e f = true → sgn e f = 1 ∨ sgn e f = -1)
    (sgn_anti : ∀ e f, e < G.m → f < G.m → G.indep e f = true → sgn f e = - sgn e f)
    (lt_trans : ∀ e f g h, e < G.m → f < G.m → g < G.m → h < G.m →
      G.indep e f = true → G.indep e g = true → G.indep e h = true →
      lt e f g = true → lt e g h = true → lt e f h = true)
    (lt_total : ∀ e f g, e < G.m → f < G.m → g < G.m → G.indep e f = true → G.indep e g = true →
      f ≠ g → lt e f g = true ∨ lt e g f = true)
    (lt_asymm : ∀ e f g, e < G.m → f < G.m → g < G.m → G.indep e f = true → G.indep e g = true →
      lt e f g = true → lt e g f = false) :
    Pattern G where
  sgn e f := if e < G.m ∧ f < G.m then sgn e f else if e < f then 1 else -1
  lt e f g := if e < G.m ∧ f < G.m ∧ g < G.m then lt e f g else decide (f < g)
  sgn_val e f h := by
    by_cases hr : e < G.m ∧ f < G.m
    · rw [if_pos hr]; exact sgn_val e f hr.1 hr.2 h
    · rw [if_neg hr]; by_cases hlt : e < f
      · rw [if_pos hlt]; exact Or.inl rfl
      · rw [if_neg hlt]; exact Or.inr rfl
  sgn_anti e f h := by
    have hne : e ≠ f := by
      intro heq; subst heq; simp [Inst.indep] at h
    by_cases hr : e < G.m ∧ f < G.m
    · rw [if_pos hr, if_pos ⟨hr.2, hr.1⟩]; exact sgn_anti e f hr.1 hr.2 h
    · rw [if_neg hr, if_neg (fun h' => hr ⟨h'.2, h'.1⟩)]
      by_cases hlt : e < f
      · rw [if_pos hlt, if_neg (by omega)] <;> rfl
      · rw [if_neg hlt, if_pos (by omega)] <;> rfl
  lt_trans e f g h hf hg hh h1 h2 := by
    by_cases he : e < G.m
    · by_cases hfr : f < G.m <;> by_cases hgr : g < G.m <;> by_cases hhr : h < G.m <;>
        simp only [he, hfr, hgr, hhr, and_self, and_true, and_false, if_true, if_false,
          decide_eq_true_eq] at h1 h2 ⊢
      · exact lt_trans e f g h he hfr hgr hhr hf hg hh h1 h2
      all_goals omega
    · simp only [he, false_and, if_false, decide_eq_true_eq] at h1 h2 ⊢; omega
  lt_total e f g hf hg hne := by
    by_cases hr : e < G.m ∧ f < G.m ∧ g < G.m
    · rw [if_pos hr, if_pos ⟨hr.1, hr.2.2, hr.2.1⟩]
      exact lt_total e f g hr.1 hr.2.1 hr.2.2 hf hg hne
    · rw [if_neg hr, if_neg (fun h' => hr ⟨h'.1, h'.2.2, h'.2.1⟩)]
      simp only [decide_eq_true_eq]; omega
  lt_asymm e f g hf hg h1 := by
    by_cases hr : e < G.m ∧ f < G.m ∧ g < G.m
    · rw [if_pos hr] at h1; rw [if_pos ⟨hr.1, hr.2.2, hr.2.1⟩]
      exact lt_asymm e f g hr.1 hr.2.1 hr.2.2 hf hg h1
    · rw [if_neg hr] at h1; rw [if_neg (fun h' => hr ⟨h'.1, h'.2.2, h'.2.1⟩)]
      simp only [decide_eq_true_eq] at h1; simp only [decide_eq_false_iff_not]; omega

/-- On the edges of `G` the pattern has the given signs. -/
theorem Pattern.ofEdges_sgn {sgn : Nat → Nat → Int} {lt : Nat → Nat → Nat → Bool} {h1 h2 h3 h4 h5}
    (e f : Nat) (he : e < G.m) (hf : f < G.m) :
    (Pattern.ofEdges (G := G) sgn lt h1 h2 h3 h4 h5).sgn e f = sgn e f := by
  show (if e < G.m ∧ f < G.m then sgn e f else if e < f then 1 else -1) = sgn e f
  rw [if_pos ⟨he, hf⟩]

/-- On the edges of `G` the pattern has the given orders. -/
theorem Pattern.ofEdges_lt {sgn : Nat → Nat → Int} {lt : Nat → Nat → Nat → Bool} {h1 h2 h3 h4 h5}
    (e f g : Nat) (he : e < G.m) (hf : f < G.m) (hg : g < G.m) :
    (Pattern.ofEdges (G := G) sgn lt h1 h2 h3 h4 h5).lt e f g = lt e f g := by
  show (if e < G.m ∧ f < G.m ∧ g < G.m then lt e f g else decide (f < g)) = lt e f g
  rw [if_pos ⟨he, hf, hg⟩]

end Thrackle
