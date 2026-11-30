/-
Every statement of the formula follows from the conditions: if an abstract pattern satisfies (K)
and (T) as stated in `Spec.lean`, then under the assignment that belongs to the pattern
(`assign`) every statement that `statements G` makes is true.
-/
import ThrackleFormula.Spec

namespace Thrackle

variable {G : Inst}

/-- For an edge with an end at `u`: the number of sides that it meets, modulo 2. -/
def headParity (P : Pattern G) (u e1 e2 r e : Nat) : Bool :=
  (G.indep e e1 && meetsSide P u e1 e2 r e e1) !=
    ((G.indep e e2 && meetsSide P u e1 e2 r e e2) != (G.indep e r && meetsSide P u e1 e2 r e r))

/-- The assignment of the unknowns that belongs to a pattern and to colours for all triangles.  The
free colour of an edge at `u` is chosen so that the equation at its other end holds. -/
def assign (P : Pattern G) (W : Nat → Nat → Nat → Nat → Colouring) : Var → Bool
  | .s e f => decide (P.sgn e f = 1)
  | .o e f g => P.lt e f g
  | .cv u e1 e2 r z => (W u e1 e2 r).v z
  | .cx u e1 e2 r a b => (W u e1 e2 r).x a b
  | .st u e1 e2 r e =>
      (W u e1 e2 r).v (if G.tail e = u then G.head e else G.tail e) != headParity P u e1 e2 r e

section
variable (P : Pattern G) (W : Nat → Nat → Nat → Nat → Colouring)

@[simp] theorem assign_s (e f : Nat) : assign P W (.s e f) = decide (P.sgn e f = 1) := rfl
@[simp] theorem assign_o (e f g : Nat) : assign P W (.o e f g) = P.lt e f g := rfl
@[simp] theorem assign_cv (u e1 e2 r z : Nat) : assign P W (.cv u e1 e2 r z) = (W u e1 e2 r).v z := rfl
@[simp] theorem assign_cx (u e1 e2 r a b : Nat) : assign P W (.cx u e1 e2 r a b) = (W u e1 e2 r).x a b := rfl
@[simp] theorem assign_st (u e1 e2 r e : Nat) : assign P W (.st u e1 e2 r e) =
    ((W u e1 e2 r).v (if G.tail e = u then G.head e else G.tail e) != headParity P u e1 e2 r e) := rfl

/-! ### Lists -/

theorem mem_of_lookup' {α β : Type} [BEq α] [LawfulBEq α] : ∀ {l : List (α × β)} {k : α} {v : β},
    l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by simp at h
  | (a, b) :: l, k, v, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hka
      have : k = a := by simpa using hka
      simp at h; simp [h, this]
    · exact List.mem_cons_of_mem _ (mem_of_lookup' h)

theorem All2.mem_right {α β : Type} {Q : α → β → Prop} : ∀ {l : List α} {bs : List β}, All2 Q l bs →
    ∀ b ∈ bs, ∃ a ∈ l, Q a b
  | _, _, .nil, b, hb => by simp at hb
  | _, _, .cons h hs, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, by simp, h⟩
    · obtain ⟨a, ha, hq⟩ := All2.mem_right hs b hb
      exact ⟨a, by simp [ha], hq⟩

/-- A loop that makes a list of statements for every element: all of them are good. -/
theorem Ret.mapM_flatten {α : Type} {good : Node → Prop} {f : α → M (List Node)} {l : List α}
    (h : ∀ a ∈ l, Ret (f a) (fun ns => ∀ n ∈ ns, good n)) :
    Ret (l.mapM f) (fun nss => ∀ n ∈ nss.flatten, good n) := by
  refine (Ret.mapM (Q := fun _ ns => ∀ n ∈ ns, good n) h).mono (fun nss hall n hn => ?_)
  obtain ⟨ns, hns, hn'⟩ := List.mem_flatten.mp hn
  obtain ⟨a, _, hq⟩ := hall.mem_right ns hns
  exact hq n hn'

/-! ### Signs and orders -/

theorem before_ret (e f g : Nat) (hf : G.indep e f = true) (hg : G.indep e g = true) (hne : f ≠ g) :
    Ret (before e f g) (fun n => n.eval (assign P W) = P.lt e f g) := by
  unfold before
  split
  · exact (mkVar_ret (assign P W) _).mono (fun n hn => by simpa using hn)
  · refine Ret.bind (mkVar_ret (assign P W) _) (fun v hv => ?_)
    refine (mkNot_ret (assign P W) v).mono (fun n hn => ?_)
    rw [hn, hv, assign_o]
    exact P.not_lt e g f hg hf (Ne.symm hne)

theorem sgnI_ret (e f : Nat) (h : G.indep e f = true) :
    Ret (sgnI e f) (fun x => x.Is (assign P W) (P.sgn e f)) := by
  unfold sgnI
  have hv := P.sgn_val e f h
  have ha := P.sgn_anti e f h
  split
  · refine Ret.bind (mkVar_ret (assign P W) _) (fun s hs => ?_)
    refine (IExpr.ite_ret (σ := assign P W) (c := s) (IExpr.ofInt_is _ 1) (IExpr.ofInt_is _ (-1))).mono (fun x hx => ?_)
    rw [hs, assign_s] at hx
    rcases hv with hv | hv
    · simpa [hv] using hx
    · simpa [hv] using hx
  · refine Ret.bind (mkVar_ret (assign P W) _) (fun s hs => ?_)
    refine (IExpr.ite_ret (σ := assign P W) (c := s) (IExpr.ofInt_is _ (-1)) (IExpr.ofInt_is _ 1)).mono (fun x hx => ?_)
    rw [hs, assign_s, ha] at hx
    rcases hv with hv | hv
    · simpa [hv] using hx
    · simpa [hv] using hx

/-! ### The graph -/

theorem indep_of_not_touches {r e : Nat} (h : G.touches r e = false) (hne : e ≠ r) :
    G.indep e r = true ∧ G.indep r e = true := by
  simp only [Inst.touches, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  simp [Inst.indep, Inst.isAt, hne, Ne.symm hne, h1, h2, h3, h4, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4]

theorem commonEnd_mem {r e : Nat} (h : G.touches r e = true) :
    G.commonEnd r e = G.tail r ∨ G.commonEnd r e = G.head r := by
  unfold Inst.commonEnd
  simp only [Inst.touches, Bool.or_eq_true, beq_iff_eq] at h
  split
  · rename_i hc
    simpa using hc
  · rename_i hc
    simp only [Bool.or_eq_true, beq_iff_eq] at hc
    rcases h with ((h | h) | h) | h
    · exact absurd (Or.inl h) hc
    · exact absurd (Or.inr h) hc
    · exact Or.inl h
    · exact Or.inr h

theorem ne_of_isAt {r e z : Nat} (h : G.isAt e z = true) (hx : z ≠ G.tail r) (hy : z ≠ G.head r) : e ≠ r := by
  intro he
  subst he
  simp only [Inst.isAt, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact hx h.symm
  · exact hy h.symm

theorem eval_ite_tt_ff (σ : Var → Bool) (c : Prop) [Decidable c] : (if c then tt else ff).eval σ = decide c := by
  split <;> simp [tt, ff, *]

/-! ### The legs -/

theorem place_touch {r e : Nat} (z : Nat) (h : G.touches r e = true) :
    place P r e z = if G.commonEnd r e = G.tail r then .cornerX else .cornerY := by
  simp [place, h]

theorem place_free {r e : Nat} (z : Nat) (h : G.touches r e = false) :
    place P r e z = if (z = G.tail e) = (P.sgn e r = 1) then .left else .right := by
  simp [place, h]

theorem place_free_or {r e : Nat} (z : Nat) (h : G.touches r e = false) :
    place P r e z = .left ∨ place P r e z = .right := by
  rw [place_free P z h]; split <;> simp

/-- The description of a leg that `legsOf` makes is right. -/
def LegOK (r e z : Nat) : Leg → Prop
  | .fix s p => G.touches r e = true ∧ s = (if G.commonEnd r e = G.tail r then 3 else 1) ∧
      p = (G.ccwFrom (G.commonEnd r e) r).length - (G.ccwFrom (G.commonEnd r e) r).idxOf e
  | .var left e' => e' = e ∧ G.touches r e = false ∧ e ≠ r ∧
      left.eval (assign P W) = decide (place P r e z = .left)

theorem legsOf_ret (r e : Nat) (hne : e ≠ r) :
    Ret (legsOf G r e) (fun l => ∀ q ∈ l, q.1.1 = e ∧ LegOK P W r e q.1.2 q.2) := by
  unfold legsOf
  split
  · rename_i ht
    refine Ret.pure (fun q hq => ?_)
    simp only [List.mem_singleton] at hq
    subst hq
    refine ⟨rfl, ht, ?_, rfl⟩
    by_cases hc : G.commonEnd r e = G.tail r <;> simp [hc]
  · rename_i ht
    have ht' : G.touches r e = false := by simpa using ht
    split
    · exact Ret.pure (by simp)
    · rename_i hloop
      have hloop' : G.tail e ≠ G.head e := by simpa using hloop
      have hind := (indep_of_not_touches ht' hne).1
      refine Ret.bind (sgnI_ret P W e r hind) (fun s hs => ?_)
      refine Ret.pure (fun q hq => ?_)
      have hv := P.sgn_val e r hind
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · refine ⟨rfl, rfl, ht', hne, ?_⟩
        rw [hs.get 1, place_free P _ ht']
        rcases hv with hv | hv <;> simp [hv]
      · refine ⟨rfl, rfl, ht', hne, ?_⟩
        rw [hs.get (-1), place_free P _ ht']
        have : ¬ G.head e = G.tail e := fun h => hloop' h.symm
        rcases hv with hv | hv <;> simp [hv, this]

theorem legs_ret (r : Nat) :
    Ret (legs G r) (fun ls => ∀ q ∈ ls, LegOK P W r q.1.1 q.1.2 q.2) := by
  unfold legs
  refine Ret.bind (Ret.mapM (Q := fun e l => ∀ q ∈ l, q.1.1 = e ∧ LegOK P W r e q.1.2 q.2)
    (fun e he => legsOf_ret P W r e (by simpa using (List.mem_filter.mp he).2))) (fun lss hall => ?_)
  refine Ret.pure (fun q hq => ?_)
  obtain ⟨l, hl, hq'⟩ := List.mem_flatten.mp hq
  obtain ⟨e, _, hQ⟩ := hall.mem_right l hl
  obtain ⟨he, hok⟩ := hQ q hq'
  rw [he]; exact hok

theorem lookupLeg_ok {r : Nat} {ls : List ((Nat × Nat) × Leg)} (h : ∀ q ∈ ls, LegOK P W r q.1.1 q.1.2 q.2)
    {e z : Nat} {l : Leg} (hl : lookupLeg ls e z = some l) : LegOK P W r e z l :=
  h ((e, z), l) (mem_of_lookup' hl)

theorem ltLeg_ret (r e z f w : Nat) (A B : Leg) (hA : LegOK P W r e z A) (hB : LegOK P W r f w B) :
    Ret (ltLeg r A B) (fun n => n.eval (assign P W) = precedes P r e z f w) := by
  cases A with
  | fix s1 p1 =>
    obtain ⟨hte, hs1, hp1⟩ := hA
    have pe := place_touch P z hte
    cases B with
    | fix s2 p2 =>
      obtain ⟨htf, hs2, hp2⟩ := hB
      have pf := place_touch P w htf
      simp only [ltLeg]
      refine Ret.pure ?_
      rw [eval_ite_tt_ff]
      unfold precedes
      rw [pe, pf]
      have le1 := List.idxOf_le_length (a := e) (l := G.ccwFrom (G.commonEnd r e) r)
      have le2 := List.idxOf_le_length (a := f) (l := G.ccwFrom (G.commonEnd r f) r)
      by_cases h1 : G.commonEnd r e = G.tail r <;> by_cases h2 : G.commonEnd r f = G.tail r
      · rw [h1] at hp1 le1; rw [h2] at hp2 le2
        simp only [h1, h2, if_true, Place.item, Nat.lt_irrefl, if_false] at hs1 hs2 ⊢
        subst hs1 hs2 hp1 hp2
        simp only [decide_eq_decide, Nat.lt_irrefl, false_or, true_and]
        omega
      · simp only [h1, h2, if_true, if_false, Place.item] at hs1 hs2 ⊢
        subst hs1 hs2
        simp
      · simp only [h1, h2, if_true, if_false, Place.item] at hs1 hs2 ⊢
        subst hs1 hs2
        simp
      · have h1' : G.commonEnd r e = G.head r := (commonEnd_mem hte).resolve_left h1
        have h2' : G.commonEnd r f = G.head r := (commonEnd_mem htf).resolve_left h2
        rw [h1'] at hp1 le1; rw [h2'] at hp2 le2
        simp only [h1, h2, if_false, Place.item, Nat.lt_irrefl] at hs1 hs2 ⊢
        subst hs1 hs2 hp1 hp2
        simp only [decide_eq_decide, Nat.lt_irrefl, false_or, true_and]
        omega
    | var ql f' =>
      obtain ⟨rfl, htf, _, hq⟩ := hB
      simp only [ltLeg]
      refine (mkIte_ret (assign P W) ql _ _).mono (fun n hn => ?_)
      rw [hn, hq, eval_ite_tt_ff, eval_ite_tt_ff]
      unfold precedes
      rw [pe]
      rcases place_free_or P w htf with pf | pf <;> rw [pf] <;>
        by_cases h1 : G.commonEnd r e = G.tail r <;> simp [h1, hs1, Place.item]
  | var pl e' =>
    obtain ⟨rfl, hte, hner, hp⟩ := hA
    cases B with
    | fix s2 p2 =>
      obtain ⟨htf, hs2, _⟩ := hB
      have pf := place_touch P w htf
      simp only [ltLeg]
      refine (mkIte_ret (assign P W) pl _ _).mono (fun n hn => ?_)
      rw [hn, hp, eval_ite_tt_ff, eval_ite_tt_ff]
      unfold precedes
      rw [pf]
      rcases place_free_or P z hte with pe | pe <;> rw [pe] <;>
        by_cases h2 : G.commonEnd r f = G.tail r <;> simp [h2, hs2, Place.item]
    | var ql f' =>
      obtain ⟨rfl, htf, hnfr, hq⟩ := hB
      have hie := (indep_of_not_touches hte hner).2
      have hif := (indep_of_not_touches htf hnfr).2
      simp only [ltLeg]
      split
      · rename_i hef
        have hef' : e' = f' := by simpa using hef
        subst hef'
        refine Ret.bind (mkNot_ret (assign P W) ql) (fun nq hnq => ?_)
        refine (mkAnd_ret (assign P W) [pl, nq]).mono (fun n hn => ?_)
        rw [hn]; simp only [List.all_cons, List.all_nil, Bool.and_true, hnq, hp, hq]
        unfold precedes
        have irr := P.lt_irrefl r e' hie
        rcases place_free_or P z hte with pe | pe <;> rcases place_free_or P w htf with pf | pf <;>
          simp [pe, pf, Place.item, irr]
      · rename_i hef
        have hef' : e' ≠ f' := by simpa using hef
        refine Ret.bind (before_ret P W r e' f' hie hif hef') (fun bf hbf => ?_)
        refine Ret.bind (mkAnd_ret (assign P W) [pl, ql]) (fun c1 hc1 => ?_)
        refine Ret.bind (mkNot_ret (assign P W) pl) (fun np hnp => ?_)
        refine Ret.bind (mkNot_ret (assign P W) ql) (fun nq hnq => ?_)
        refine Ret.bind (mkAnd_ret (assign P W) [np, nq]) (fun c2 hc2 => ?_)
        refine Ret.bind (mkNot_ret (assign P W) bf) (fun nbf hnbf => ?_)
        refine Ret.bind (mkIte_ret (assign P W) c2 nbf pl) (fun inner hinner => ?_)
        refine (mkIte_ret (assign P W) c1 bf inner).mono (fun n hn => ?_)
        rw [hn, hinner, hc1, hc2, hnbf, hbf]
        simp only [List.all_cons, List.all_nil, Bool.and_true, hnp, hnq, hp, hq]
        unfold precedes
        have nl := P.not_lt r e' f' hie hif hef'
        rcases place_free_or P z hte with pe | pe <;> rcases place_free_or P w htf with pf | pf <;>
          simp [pe, pf, Place.item, nl]

theorem between_ret (r : Nat) (a b c : Nat × Nat) (A B C : Leg) (hA : LegOK P W r a.1 a.2 A)
    (hB : LegOK P W r b.1 b.2 B) (hC : LegOK P W r c.1 c.2 C) :
    Ret (between r A B C) (fun n => n.eval (assign P W) = inside P r a b c) := by
  unfold between
  refine Ret.bind (ltLeg_ret P W r _ _ _ _ A B hA hB) (fun ab hab => ?_)
  refine Ret.bind (ltLeg_ret P W r _ _ _ _ A C hA hC) (fun ac hac => ?_)
  refine Ret.bind (ltLeg_ret P W r _ _ _ _ C B hC hB) (fun cb hcb => ?_)
  refine Ret.bind (mkAnd_ret (assign P W) [ac, cb]) (fun both hboth => ?_)
  refine Ret.bind (mkOr_ret (assign P W) [ac, cb]) (fun either heither => ?_)
  refine (mkIte_ret (assign P W) ab both either).mono (fun n hn => ?_)
  rw [hn, hab, hboth, heither]
  simp [inside, hac, hcb]

theorem onLeg_ret (r e z f : Nat) (hre : e ≠ r) (hef : G.indep e f = true) (hfr : f ≠ r) :
    Ret (onLeg G r e z f) (fun n => n.eval (assign P W) = meetsLeg P r e z f) := by
  unfold onLeg
  split
  · rename_i ht
    exact Ret.pure (by simp [meetsLeg, ht, tt])
  · rename_i ht
    have ht' : G.touches r e = false := by simpa using ht
    have hier := (indep_of_not_touches ht' hre).1
    refine Ret.bind (before_ret P W e f r hef hier hfr) (fun bf hbf => ?_)
    split
    · rename_i hz
      have hz' : z = G.tail e := by simpa using hz
      exact Ret.pure (by simp [meetsLeg, ht', hz', hbf])
    · rename_i hz
      have hz' : ¬ z = G.tail e := by simpa using hz
      refine (mkNot_ret (assign P W) bf).mono (fun n hn => ?_)
      rw [hn, hbf]
      simp [meetsLeg, ht', hz', P.not_lt e f r hef hier hfr]

/-! ### Condition (K) -/

theorem indep_comm (e f : Nat) : G.indep e f = G.indep f e := by
  unfold Inst.indep Inst.isAt
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
  omega

theorem k1Stmt_ret (r : Nat) (hK : K1 P r) (ls : List ((Nat × Nat) × Leg))
    (hls : ∀ q ∈ ls, LegOK P W r q.1.1 q.1.2 q.2) (z : Nat) (abc : Nat × Nat × Nat) :
    Ret (k1Stmt G r ls z abc) (fun ns => ∀ n ∈ ns, n.eval (assign P W) = true) := by
  unfold k1Stmt
  split
  · rename_i hg
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hg
    obtain ⟨⟨hzx, hzy⟩, hord⟩ := hg
    split
    · rename_i la lc lb ha hc hb
      refine Ret.bind (between_ret P W r (abc.1, z) (abc.2.2, z) (abc.2.1, z) la lc lb
        (lookupLeg_ok P W hls ha) (lookupLeg_ok P W hls hc) (lookupLeg_ok P W hls hb)) (fun n hn => ?_)
      refine Ret.pure (fun m hm => ?_)
      have : m = n := by simpa using hm
      rw [this, hn]
      exact hK z abc.1 abc.2.1 abc.2.2 0 hzx hzy (by simpa using hord)
    · exact Ret.pure (by simp)
  · exact Ret.pure (by simp)

theorem orient_false (e z : Nat) : orient G e z false = epsIn G e z := by
  unfold orient epsIn
  by_cases h : z = G.tail e <;> simp [h]

theorem orient_true (e z : Nat) : orient G e z true = epsOut G e z := by
  unfold orient epsOut
  by_cases h : z = G.tail e <;> simp [h]

theorem eps_ne_zero (e z : Nat) : epsIn G e z ≠ 0 ∧ epsOut G e z ≠ 0 := by
  unfold epsIn epsOut
  by_cases h : z = G.tail e <;> simp [h]

/-- The value of one term of the sum of (K2), as the formula computes it. -/
def termVal (r z w : Nat) (q : (Nat × Int) × (Nat × Int)) : Int :=
  if meetsLeg P r q.1.1 z q.2.1 && meetsLeg P r q.2.1 w q.1.1 then P.sgn q.1.1 q.2.1 * (q.1.2 * q.2.2) else 0

theorem k2Term_ret (r z w : Nat) (q : (Nat × Int) × (Nat × Int)) (hi : G.indep q.1.1 q.2.1 = true)
    (he : q.1.1 ≠ r) (hf : q.2.1 ≠ r) (hε : q.1.2 * q.2.2 ≠ 0) :
    Ret (k2Term G r z w q) (fun x => x.Is (assign P W) (termVal P r z w q)) := by
  unfold k2Term
  refine Ret.bind (onLeg_ret P W r q.1.1 z q.2.1 he hi hf) (fun l1 h1 => ?_)
  refine Ret.bind (onLeg_ret P W r q.2.1 w q.1.1 hf (by rw [indep_comm]; exact hi) he) (fun l2 h2 => ?_)
  refine Ret.bind (mkAnd_ret (assign P W) [l1, l2]) (fun cond hc => ?_)
  refine Ret.bind (sgnI_ret P W q.1.1 q.2.1 hi) (fun s hs => ?_)
  refine (IExpr.ite_ret (σ := assign P W) (c := cond) (IExpr.mulConst_is hs hε) (IExpr.ofInt_is _ 0)).mono (fun x hx => ?_)
  rw [hc] at hx
  simpa [termVal, h1, h2] using hx

theorem All2.to_map {α β : Type} {R : β → Int → Prop} {v : α → Int} : ∀ {l : List α} {bs : List β},
    All2 (fun a b => R b (v a)) l bs → All2 R bs (l.map v)
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons h (All2.to_map hs)

theorem All2.nil_left {α β : Type} {Q : α → β → Prop} {l : List α} (h : All2 Q l []) : l = [] := by
  cases h; rfl

theorem totalOf_ret (σ : Var → Bool) {terms : List IExpr} {vals : List Int} (h : All2 (IExpr.Is σ) terms vals) :
    Ret (totalOf terms) (fun x => x.Is σ vals.sum) := by
  unfold totalOf
  split
  · rename_i hemp
    have : terms = [] := by simpa using hemp
    subst this
    cases h
    exact Ret.pure (by simpa using IExpr.ofInt_is σ 0)
  · exact IExpr.sum_ret h

theorem k2Stmt_ret (r : Nat) (hK : K2 P r) (ls : List ((Nat × Nat) × Leg))
    (hls : ∀ q ∈ ls, LegOK P W r q.1.1 q.1.2 q.2) (cd : (Nat × Nat × Nat) × (Nat × Nat × Nat)) :
    Ret (k2Stmt G r ls cd) (fun ns => ∀ n ∈ ns, n.eval (assign P W) = true) := by
  obtain ⟨⟨z, e1, e2⟩, ⟨w, f1, f2⟩⟩ := cd
  unfold k2Stmt
  simp only
  split
  · exact Ret.pure (by simp)
  rename_i hzw
  have hzw' : z ≠ w := by simpa using hzw
  split
  · exact Ret.pure (by simp)
  rename_i hg
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hzx, hzy⟩, hwx⟩, hwy⟩, he12⟩, hf12⟩, hae1⟩, hae2⟩, haf1⟩, haf2⟩, hm1⟩, hm2⟩, hm3⟩, hm4⟩ := hg
  have hne1 : e1 ≠ r := ne_of_isAt hae1 hzx hzy
  have hne2 : e2 ≠ r := ne_of_isAt hae2 hzx hzy
  have hnf1 : f1 ≠ r := ne_of_isAt haf1 hwx hwy
  have hnf2 : f2 ≠ r := ne_of_isAt haf2 hwx hwy
  split
  · rename_i P1 P2 Q1 Q2 hP1 hP2 hQ1 hQ2
    have okP1 := lookupLeg_ok P W hls hP1
    have okP2 := lookupLeg_ok P W hls hP2
    have okQ1 := lookupLeg_ok P W hls hQ1
    have okQ2 := lookupLeg_ok P W hls hQ2
    refine Ret.bind (Ret.mapM (Q := fun q t => IExpr.Is (assign P W) t (termVal P r z w q)) (fun q hq => ?_)) (fun terms hterms => ?_)
    · obtain ⟨hq1, hq2⟩ := List.mem_filter.mp hq
      simp only [List.flatMap_cons, List.map_cons, List.map_nil, List.flatMap_nil, List.append_nil, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq1
      have e1n := eps_ne_zero (G := G) e1 z
      have e2n := eps_ne_zero (G := G) e2 z
      have f1n := eps_ne_zero (G := G) f1 w
      have f2n := eps_ne_zero (G := G) f2 w
      rcases hq1 with rfl | rfl | rfl | rfl
      · exact k2Term_ret P W r z w _ hq2 hne1 hnf1 (by simp only [orient_false]; exact Int.mul_ne_zero e1n.1 f1n.1)
      · exact k2Term_ret P W r z w _ hq2 hne1 hnf2 (by simp only [orient_false, orient_true]; exact Int.mul_ne_zero e1n.1 f2n.2)
      · exact k2Term_ret P W r z w _ hq2 hne2 hnf1 (by simp only [orient_false, orient_true]; exact Int.mul_ne_zero e2n.2 f1n.1)
      · exact k2Term_ret P W r z w _ hq2 hne2 hnf2 (by simp only [orient_true]; exact Int.mul_ne_zero e2n.2 f2n.2)
    refine Ret.bind (between_ret P W r (e1, z) (e2, z) (f1, w) P1 P2 Q1 okP1 okP2 okQ1) (fun i3 h3 => ?_)
    refine Ret.bind (between_ret P W r (e1, z) (e2, z) (f2, w) P1 P2 Q2 okP1 okP2 okQ2) (fun i4 h4 => ?_)
    refine Ret.bind (mkEq_ret (assign P W) i3 i4) (fun same hsame => ?_)
    refine Ret.bind (IExpr.ite_ret (σ := assign P W) (c := i3) (IExpr.ofInt_is _ 1) (IExpr.ofInt_is _ (-1))) (fun inner hinner => ?_)
    refine Ret.bind (IExpr.ite_ret (σ := assign P W) (c := same) (IExpr.ofInt_is _ 0) hinner) (fun want hwant => ?_)
    have hvals := All2.to_map hterms
    refine Ret.bind (totalOf_ret (assign P W) hvals) (fun total htot => ?_)
    refine Ret.bind (IExpr.eqI_ret htot hwant) (fun st hst => ?_)
    refine Ret.pure (fun n hn => ?_)
    have : n = st := by simpa using hn
    rw [this, hst, decide_eq_true_eq]
    have hspec := hK z w e1 e2 f1 f2 hm1 hm2 hm3 hm4 hzw' hzx hzy hwx hwy he12 hf12 hae1 hae2 haf1 haf2
    rw [hsame, h3, h4]
    simp only [List.flatMap_cons, List.map_cons, List.map_nil, List.flatMap_nil, List.append_nil, List.cons_append,
      List.nil_append]
    simp only [orient_false, orient_true]
    have key : ∀ (e f : Nat) (a b : Int),
        (if G.indep e f = true then termVal P r z w ((e, a), (f, b)) else 0) = k2term P r z w e a f b := by
      intro e f a b
      unfold termVal k2term
      by_cases hi : G.indep e f = true
      · by_cases hm : (meetsLeg P r e z f && meetsLeg P r f w e) = true
        · simp [hi, hm, Int.mul_comm]
        · simp [hi, hm]
      · simp [hi]
    have hsum : (((([((e1, epsIn G e1 z), (f1, epsIn G f1 w)), ((e1, epsIn G e1 z), (f2, epsOut G f2 w)),
        ((e2, epsOut G e2 z), (f1, epsIn G f1 w)), ((e2, epsOut G e2 z), (f2, epsOut G f2 w))] : List ((Nat × Int) × (Nat × Int))).filter
          (fun q => G.indep q.1.1 q.2.1)).map (termVal P r z w)).sum)
        = k2term P r z w e1 (epsIn G e1 z) f1 (epsIn G f1 w) + k2term P r z w e1 (epsIn G e1 z) f2 (epsOut G f2 w)
          + k2term P r z w e2 (epsOut G e2 z) f1 (epsIn G f1 w) + k2term P r z w e2 (epsOut G e2 z) f2 (epsOut G f2 w) := by
      rw [← key, ← key, ← key, ← key]
      by_cases a1 : G.indep e1 f1 = true <;> by_cases a2 : G.indep e1 f2 = true <;>
        by_cases a3 : G.indep e2 f1 = true <;> by_cases a4 : G.indep e2 f2 = true <;>
        simp [List.filter, a1, a2, a3, a4, Int.add_assoc]
    rw [hsum, hspec]
    cases inside P r (e1, z) (e2, z) (f1, w) <;> cases inside P r (e1, z) (e2, z) (f2, w) <;> simp
  · exact Ret.pure (by simp)

theorem cutStmts_ret (r : Nat) (h1 : K1 P r) (h2 : K2 P r) :
    Ret (cutStmts G r) (fun ns => ∀ n ∈ ns, n.eval (assign P W) = true) := by
  unfold cutStmts
  refine Ret.bind (legs_ret P W r) (fun ls hls => ?_)
  simp only
  refine Ret.bind (Ret.mapM_flatten (good := fun n => n.eval (assign P W) = true)
    (fun zt _ => k1Stmt_ret P W r h1 ls hls zt.1 zt.2)) (fun k1 hk1 => ?_)
  refine Ret.bind (Ret.mapM_flatten (good := fun n => n.eval (assign P W) = true)
    (fun cd _ => k2Stmt_ret P W r h2 ls hls cd)) (fun k2 hk2 => ?_)
  refine Ret.pure (fun n hn => ?_)
  rcases List.mem_append.mp hn with h | h
  · exact hk1 n h
  · exact hk2 n h

/-! ### The orders are linear -/

theorem orderStmt_ret (e : Nat) (fgh : Nat × Nat × Nat) :
    Ret (orderStmt G e fgh) (fun ns => ∀ n ∈ ns, n.eval (assign P W) = true) := by
  obtain ⟨f, g, h⟩ := fgh
  unfold orderStmt
  simp only
  split
  · rename_i hgd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hgd
    obtain ⟨⟨⟨⟨hf, hg⟩, hh⟩, hfg⟩, hgh⟩ := hgd
    refine Ret.bind (mkVar_ret (assign P W) _) (fun a ha => ?_)
    refine Ret.bind (mkVar_ret (assign P W) _) (fun b hb => ?_)
    refine Ret.bind (mkVar_ret (assign P W) _) (fun c hc => ?_)
    refine Ret.bind (mkNot_ret (assign P W) a) (fun na hna => ?_)
    refine Ret.bind (mkNot_ret (assign P W) b) (fun nb hnb => ?_)
    refine Ret.bind (mkOr_ret (assign P W) [na, nb, c]) (fun s1 hs1 => ?_)
    refine Ret.bind (mkNot_ret (assign P W) c) (fun nc hnc => ?_)
    refine Ret.bind (mkOr_ret (assign P W) [a, b, nc]) (fun s2 hs2 => ?_)
    refine Ret.pure (fun n hn => ?_)
    rw [assign_o] at ha hb hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl
    · rw [hs1]
      simp only [List.any_cons, List.any_nil, Bool.or_false, hna, hnb, ha, hb, hc]
      cases h1 : P.lt e f g <;> cases h2 : P.lt e g h <;> simp
      exact P.lt_trans e f g h hf hg hh h1 h2
    · rw [hs2]
      simp only [List.any_cons, List.any_nil, Bool.or_false, hnc, ha, hb, hc]
      cases h1 : P.lt e f g <;> cases h2 : P.lt e g h <;> simp
      -- g before f and h before g, so h before f
      have h1' : P.lt e g f = true := by
        rcases P.lt_total e f g hf hg (Nat.ne_of_lt hfg) with h' | h'
        · rw [h1] at h'; simp at h'
        · exact h'
      have h2' : P.lt e h g = true := by
        rcases P.lt_total e g h hg hh (Nat.ne_of_lt hgh) with h' | h'
        · rw [h2] at h'; simp at h'
        · exact h'
      exact P.lt_asymm e h f hh hf (P.lt_trans e h g f hh hg hf h2' h1')
  · exact Ret.pure (by simp)

/-! ### Condition (T) -/

/-- The parity of the number of elements of the list for which `v` is true. -/
def xorMap {α : Type} (l : List α) (v : α → Bool) : Bool := l.foldr (fun a acc => v a != acc) false

theorem xorMap_filter {α : Type} (p v : α → Bool) : ∀ l : List α, xorMap (l.filter p) v = xorMap l (fun a => p a && v a)
  | [] => rfl
  | a :: l => by
    by_cases h : p a = true
    · simp [List.filter, h, xorMap] at *
      rw [← xorMap, ← xorMap, xorMap_filter p v l]
    · simp [List.filter, h, xorMap] at *
      rw [← xorMap, ← xorMap, xorMap_filter p v l]

theorem foldlM_xor_ret (σ : Var → Bool) (step : Nat × Node → M Node) (v : Nat × Node → Bool) :
    ∀ (L : List (Nat × Node)) (acc : Node), (∀ sh ∈ L, Ret (step sh) (fun t => t.eval σ = v sh)) →
      Ret (L.foldlM (fun acc sh => step sh >>= fun t => mkXor acc t) acc)
        (fun n => n.eval σ = (acc.eval σ != xorMap L v))
  | [], acc, _ => by
      rw [List.foldlM_nil]; exact Ret.pure (by simp [xorMap])
  | sh :: L, acc, h => by
      rw [List.foldlM_cons]
      have h1 : Ret (step sh >>= fun t => mkXor acc t) (fun n => n.eval σ = (acc.eval σ != v sh)) :=
        Ret.bind (h sh (by simp)) (fun t ht => (mkXor_ret σ acc t).mono (fun n hn => by rw [hn, ht]))
      refine Ret.bind h1 (fun acc' hacc' => ?_)
      refine (foldlM_xor_ret σ step v L acc' (fun sh' hsh' => h sh' (by simp [hsh']))).mono (fun n hn => ?_)
      rw [hn, hacc']
      simp only [xorMap, List.foldr_cons]
      cases acc.eval σ <;> cases v sh <;> simp

/-- The colours `c` are as (T) asks for the triangle `(u; e1, e2; r)`. -/
def ColOK (u e1 e2 r : Nat) (c : Colouring) : Prop :=
  ∀ (e : Nat) (p q : Pt), e < G.m → e ≠ e1 → e ≠ e2 → e ≠ r →
    isPt G u e1 e2 r e p = true → isPt G u e1 e2 r e q = true → ptLt P e p q = true →
    (c.at G e p != c.at G e q) =
      (sideCounts P u e1 e2 r e p q e1 != (sideCounts P u e1 e2 r e p q e2 != sideCounts P u e1 e2 r e p q r))

theorem meets_ret (u e1 e2 r s e : Nat) (ht : IsTriangle G u e1 e2 r) (hs : s = e1 ∨ s = e2 ∨ s = r)
    (hes : G.indep e s = true) (hne1 : e ≠ e1) (hne2 : e ≠ e2) (hner : e ≠ r) :
    Ret (meets G u e1 e2 r s e) (fun n => n.eval (assign P W) = meetsSide P u e1 e2 r e s) := by
  obtain ⟨_, _, _, _, _, _, hr1, hr2⟩ := ht
  have hse : G.indep s e = true := by rw [indep_comm]; exact hes
  unfold meets
  split
  · rename_i hsr
    have hsr' : s = r := by simpa using hsr
    subst hsr'
    refine Ret.bind (before_ret P W s e1 e hr1 hse (Ne.symm hne1)) (fun a ha => ?_)
    refine Ret.bind (before_ret P W s e2 e hr2 hse (Ne.symm hne2)) (fun b hb => ?_)
    refine (mkXor_ret (assign P W) a b).mono (fun n hn => ?_)
    rw [hn, ha, hb]
    have n1 := P.not_lt s e1 e hr1 hse (Ne.symm hne1)
    have n2 := P.not_lt s e2 e hr2 hse (Ne.symm hne2)
    simp only [meetsSide, ↓reduceIte]
    rw [← n1, ← n2]
    cases P.lt s e1 e <;> cases P.lt s e2 e <;> rfl
  · rename_i hsr
    have hsr' : s ≠ r := by simpa using hsr
    have hsr2 : G.indep s r = true := by
      rcases hs with rfl | rfl | h
      · rw [indep_comm]; exact hr1
      · rw [indep_comm]; exact hr2
      · exact absurd h hsr'
    split
    · rename_i hu
      have hu' : G.tail s = u := by simpa using hu
      refine (before_ret P W s e r hse hsr2 hner).mono (fun n hn => ?_)
      rw [hn]; simp [meetsSide, hsr', hu']
    · rename_i hu
      have hu' : ¬ G.tail s = u := by simpa using hu
      refine (before_ret P W s r e hsr2 hse (Ne.symm hner)).mono (fun n hn => ?_)
      rw [hn]; simp [meetsSide, hsr', hu']

/-- What `hitsOf` returns: for every side that `e` crosses, the expression "`e` meets it". -/
def HitsOK (u e1 e2 r e : Nat) (hits : List (Nat × Node)) : Prop :=
  All2 (fun s (sh : Nat × Node) => sh.1 = s ∧ sh.2.eval (assign P W) = meetsSide P u e1 e2 r e s)
    ([e1, e2, r].filter (G.indep e)) hits

theorem hitsOf_ret (u e1 e2 r e : Nat) (ht : IsTriangle G u e1 e2 r) (hne1 : e ≠ e1) (hne2 : e ≠ e2) (hner : e ≠ r) :
    Ret (hitsOf G u e1 e2 r e) (HitsOK P W u e1 e2 r e) := by
  unfold hitsOf HitsOK
  refine Ret.mapM (fun s hs => ?_)
  obtain ⟨hs1, hs2⟩ := List.mem_filter.mp hs
  have hs3 : s = e1 ∨ s = e2 ∨ s = r := by simpa using hs1
  refine Ret.bind (meets_ret P W u e1 e2 r s e ht hs3 hs2 hne1 hne2 hner) (fun h hh => ?_)
  exact Ret.pure ⟨rfl, hh⟩

theorem xorMap_hits {σ : Var → Bool} {m : Nat → Bool} (g : Nat → Bool) : ∀ {sides : List Nat} {hits : List (Nat × Node)},
    All2 (fun s (sh : Nat × Node) => sh.1 = s ∧ sh.2.eval σ = m s) sides hits →
    xorMap hits (fun sh => sh.2.eval σ && g sh.1) = xorMap sides (fun s => m s && g s)
  | _, _, .nil => rfl
  | _, _, .cons h hs => by
      have ih := xorMap_hits g hs
      simp only [xorMap, List.foldr_cons] at ih ⊢
      rw [ih, h.2, h.1]

/-- the three sides, each counted if `e` crosses it, meets it on the triangle, and `g` holds -/
def sideParity (u e1 e2 r e : Nat) (g : Nat → Bool) : Bool :=
  ((G.indep e e1 && meetsSide P u e1 e2 r e e1) && g e1) !=
    (((G.indep e e2 && meetsSide P u e1 e2 r e e2) && g e2) != ((G.indep e r && meetsSide P u e1 e2 r e r) && g r))

theorem xorMap_sides (u e1 e2 r e : Nat) (g : Nat → Bool) {hits : List (Nat × Node)} (hh : HitsOK P W u e1 e2 r e hits) :
    xorMap hits (fun sh => sh.2.eval (assign P W) && g sh.1) = sideParity P u e1 e2 r e g := by
  rw [xorMap_hits g hh, xorMap_filter]
  simp [xorMap, sideParity, Bool.and_assoc]

theorem accTo_ret (u e1 e2 r e f : Nat) (hits : List (Nat × Node)) (start : Node) (hh : HitsOK P W u e1 e2 r e hits)
    (hef : G.indep e f = true) (hf1 : f ≠ e1) (hf2 : f ≠ e2) (hfr : f ≠ r) :
    Ret (accTo e f hits start)
      (fun n => n.eval (assign P W) = (start.eval (assign P W) != sideParity P u e1 e2 r e (fun s => P.lt e s f))) := by
  unfold accTo
  refine (foldlM_xor_ret (assign P W) (fun sh => before e sh.1 f >>= fun b => mkAnd [sh.2, b])
    (fun sh => sh.2.eval (assign P W) && P.lt e sh.1 f) hits start (fun sh hsh => ?_)).mono (fun n hn => ?_)
  · obtain ⟨s, hs, hs1, _⟩ := hh.mem_right sh hsh
    obtain ⟨hs2, hs3⟩ := List.mem_filter.mp hs
    have hs4 : s = e1 ∨ s = e2 ∨ s = r := by simpa using hs2
    have hsf : sh.1 ≠ f := by
      rw [hs1]; rcases hs4 with rfl | rfl | rfl
      · exact Ne.symm hf1
      · exact Ne.symm hf2
      · exact Ne.symm hfr
    refine Ret.bind (before_ret P W e sh.1 f (by rw [hs1]; exact hs3) hef hsf) (fun b hb => ?_)
    exact (mkAnd_ret (assign P W) [sh.2, b]).mono (fun t ht => by simp [ht, hb])
  · rw [hn, xorMap_sides P W u e1 e2 r e (fun s => P.lt e s f) hh]

theorem accAll_ret (u e1 e2 r e : Nat) (hits : List (Nat × Node)) (start : Node) (hh : HitsOK P W u e1 e2 r e hits) :
    Ret (accAll hits start)
      (fun n => n.eval (assign P W) = (start.eval (assign P W) != headParity P u e1 e2 r e)) := by
  unfold accAll
  refine (foldlM_xor_ret (assign P W) (fun sh => (pure sh.2 : M Node))
    (fun sh => sh.2.eval (assign P W) && (fun _ => true) sh.1) hits start (fun sh _ => Ret.pure (by simp))).mono (fun n hn => ?_)
  rw [hn, xorMap_sides P W u e1 e2 r e (fun _ => true) hh]
  simp [sideParity, headParity]

theorem colourOfEnd_ret (u e1 e2 r z e : Nat) :
    Ret (colourOfEnd u e1 e2 r z e) (fun n => n.eval (assign P W) =
      if z = u then ((W u e1 e2 r).v (if G.tail e = u then G.head e else G.tail e) != headParity P u e1 e2 r e)
      else (W u e1 e2 r).v z) := by
  unfold colourOfEnd
  split
  · rename_i hz
    have hz' : z = u := by simpa using hz
    exact (mkVar_ret (assign P W) _).mono (fun n hn => by rw [hn]; simp [hz'])
  · rename_i hz
    have hz' : ¬ z = u := by simpa using hz
    exact (mkVar_ret (assign P W) _).mono (fun n hn => by rw [hn]; simp [hz'])

theorem bool_tail : ∀ (X S R : Bool), (S != X) = R → (X == (S != R)) = true := by decide

theorem bool_head : ∀ (X H A1 A2 A3 L1 L2 L3 M1 M2 M3 : Bool),
    (A1 = true → M1 = !L1) → (A2 = true → M2 = !L2) → (A3 = true → M3 = !L3) →
    (X != H) = ((A1 && M1) != ((A2 && M2) != (A3 && M3))) →
    (X == ((H != (A1 != (A2 != A3))) != ((A1 && L1) != ((A2 && L2) != (A3 && L3))))) = true := by decide

theorem crossEq_ret (u e1 e2 r e : Nat) (hc : ColOK P u e1 e2 r (W u e1 e2 r)) (he : e < G.m)
    (hne1 : e ≠ e1) (hne2 : e ≠ e2) (hner : e ≠ r) (hloop : G.tail e ≠ G.head e)
    (hits : List (Nat × Node)) (hh : HitsOK P W u e1 e2 r e hits) (start : Node)
    (hstart : start.eval (assign P W) = if G.tail e = u then ((W u e1 e2 r).v (G.head e) != headParity P u e1 e2 r e)
      else (W u e1 e2 r).v (G.tail e))
    (f : Nat) (hfm : f < G.m) (hef : G.indep e f = true) (hf1 : f ≠ e1) (hf2 : f ≠ e2) (hfr : f ≠ r) :
    Ret (crossEq u e1 e2 r e hits start f) (fun n => n.eval (assign P W) = true) := by
  unfold crossEq
  refine Ret.bind (mkVar_ret (assign P W) _) (fun cin hcin => ?_)
  refine Ret.bind (accTo_ret P W u e1 e2 r e f hits start hh hef hf1 hf2 hfr) (fun acc hacc => ?_)
  refine (mkEq_ret (assign P W) cin acc).mono (fun n hn => ?_)
  rw [hn, hcin, hacc, hstart, assign_cx]
  have hptf : isPt G u e1 e2 r e (.cross f) = true := by simp [isPt, hfm, hef, hf1, hf2, hfr]
  by_cases htu : G.tail e = u
  · -- the tail is `u`: use the equation for the crossing and the head
    have hhu : ¬ G.head e = u := fun h => hloop (htu.trans h.symm)
    have hpth : isPt G u e1 e2 r e .head = true := by simp [isPt, hhu]
    have hspec := hc e (.cross f) .head he hne1 hne2 hner hptf hpth rfl
    simp only [Colouring.at, sideCounts, sideBetween, Bool.and_true] at hspec
    simp only [htu, if_true, sideParity]
    refine bool_head _ _ _ _ _ _ _ _ _ _ _ (fun h => ?_) (fun h => ?_) (fun h => ?_) hspec
    · have : G.indep e e1 = true := by simp only [Bool.and_eq_true] at h; exact h.1
      exact (P.not_lt e e1 f this hef (Ne.symm hf1)).symm
    · have : G.indep e e2 = true := by simp only [Bool.and_eq_true] at h; exact h.1
      exact (P.not_lt e e2 f this hef (Ne.symm hf2)).symm
    · have : G.indep e r = true := by simp only [Bool.and_eq_true] at h; exact h.1
      exact (P.not_lt e r f this hef (Ne.symm hfr)).symm
  · -- the tail has a colour: use the equation for the tail and the crossing
    have hptt : isPt G u e1 e2 r e .tail = true := by simp [isPt, htu]
    have hspec := hc e .tail (.cross f) he hne1 hne2 hner hptt hptf rfl
    simp only [Colouring.at, sideCounts, sideBetween, Bool.true_and] at hspec
    simp only [htu, if_false, sideParity]
    exact bool_tail _ _ _ hspec

theorem triEdge_ret (u e1 e2 r e : Nat) (ht : IsTriangle G u e1 e2 r) (hc : ColOK P u e1 e2 r (W u e1 e2 r))
    (he : e < G.m) (hne1 : e ≠ e1) (hne2 : e ≠ e2) (hner : e ≠ r) :
    Ret (triEdge G u e1 e2 r e) (fun ns => ∀ n ∈ ns, n.eval (assign P W) = true) := by
  unfold triEdge
  split
  · exact Ret.pure (by simp)
  rename_i hloop
  have hloop' : G.tail e ≠ G.head e := by simpa using hloop
  refine Ret.bind (colourOfEnd_ret P W u e1 e2 r (G.tail e) e) (fun start hstart => ?_)
  have hstart' : start.eval (assign P W) = if G.tail e = u then ((W u e1 e2 r).v (G.head e) != headParity P u e1 e2 r e)
      else (W u e1 e2 r).v (G.tail e) := by
    rw [hstart]; by_cases h : G.tail e = u <;> simp [h]
  refine Ret.bind (hitsOf_ret P W u e1 e2 r e ht hne1 hne2 hner) (fun hits hh => ?_)
  refine Ret.bind (Ret.mapM (Q := fun _ n => n.eval (assign P W) = true) (fun f hf => ?_)) (fun eqs heqs => ?_)
  · obtain ⟨hf1, hf2⟩ := List.mem_filter.mp hf
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hf2
    exact crossEq_ret P W u e1 e2 r e hc he hne1 hne2 hner hloop' hits hh start hstart' f (List.mem_range.mp hf1)
      hf2.2 hf2.1.1.1 hf2.1.1.2 hf2.1.2
  refine Ret.bind (accAll_ret P W u e1 e2 r e hits start hh) (fun acc hacc => ?_)
  refine Ret.bind (colourOfEnd_ret P W u e1 e2 r (G.head e) e) (fun cend hcend => ?_)
  refine Ret.bind (mkEq_ret (assign P W) cend acc) (fun last hlast => ?_)
  refine Ret.pure (fun n hn => ?_)
  rcases List.mem_append.mp hn with h | h
  · obtain ⟨f, _, hq⟩ := heqs.mem_right n h
    exact hq
  · have : n = last := by simpa using h
    rw [this, hlast, hcend, hacc, hstart']
    by_cases htu : G.tail e = u
    · have hhu : ¬ G.head e = u := fun h => hloop' (htu.trans h.symm)
      simp only [htu, hhu, if_true, if_false]
      cases (W u e1 e2 r).v (G.head e) <;> cases headParity P u e1 e2 r e <;> rfl
    · by_cases hhu : G.head e = u
      · simp only [htu, hhu, if_true, if_false]
        cases (W u e1 e2 r).v (G.tail e) <;> cases headParity P u e1 e2 r e <;> rfl
      · have hptt : isPt G u e1 e2 r e .tail = true := by simp [isPt, htu]
        have hpth : isPt G u e1 e2 r e .head = true := by simp [isPt, hhu]
        have hspec := hc e .tail .head he hne1 hne2 hner hptt hpth rfl
        simp only [Colouring.at, sideCounts, sideBetween, Bool.and_true] at hspec
        simp only [htu, hhu, if_false]
        unfold headParity
        exact bool_tail _ _ _ hspec

theorem triStmts_ret (hT : ∀ u e1 e2 r, IsTriangle G u e1 e2 r → ColOK P u e1 e2 r (W u e1 e2 r))
    (t : Nat × Nat × Nat × Nat) :
    Ret (triStmts G t) (fun ns => ∀ n ∈ ns, n.eval (assign P W) = true) := by
  obtain ⟨u, e1, e2, r⟩ := t
  unfold triStmts
  simp only
  split
  · rename_i hg
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hg
    obtain ⟨⟨⟨⟨⟨⟨⟨hm1, hm2⟩, hmr⟩, h12⟩, ha1⟩, ha2⟩, hr1⟩, hr2⟩ := hg
    have ht : IsTriangle G u e1 e2 r := ⟨hm1, hm2, hmr, h12, ha1, ha2, hr1, hr2⟩
    refine Ret.bind (Ret.mapM_flatten (good := fun n => n.eval (assign P W) = true) (fun e he => ?_)) (fun l hl => Ret.pure hl)
    obtain ⟨he1, he2⟩ := List.mem_filter.mp he
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at he2
    exact triEdge_ret P W u e1 e2 r e ht (hT u e1 e2 r ht) (List.mem_range.mp he1) he2.1.1 he2.1.2 he2.2
  · exact Ret.pure (by simp)

end

/-! ### All statements -/

instance : Inhabited Colouring := ⟨⟨fun _ => false, fun _ _ => false⟩⟩

open Classical in
/-- Colours for every triangle, as (T) gives them. -/
noncomputable def colours (P : Pattern G) : Nat → Nat → Nat → Nat → Colouring :=
  fun u e1 e2 r => if h : T P u e1 e2 r then Classical.choose h else default

theorem colours_ok (P : Pattern G) (hS : Satisfies P) (u e1 e2 r : Nat) (ht : IsTriangle G u e1 e2 r) :
    ColOK P u e1 e2 r (colours P u e1 e2 r) := by
  have h := hS.t u e1 e2 r ht
  simp only [colours, dif_pos h]
  exact Classical.choose_spec h

/-- If the pattern satisfies (K) and (T), every statement of the formula is true under its assignment. -/
theorem statements_ret (P : Pattern G) (hS : Satisfies P) :
    Ret (statements G) (fun ns => ∀ n ∈ ns, n.eval (assign P (colours P)) = true) := by
  unfold statements
  refine Ret.bind (Q := fun _ => True) (fun _ => trivial) (fun _ _ => ?_)
  refine Ret.bind (Ret.mapM_flatten (good := fun n => n.eval (assign P (colours P)) = true)
    (fun et _ => orderStmt_ret P (colours P) et.1 et.2)) (fun ord hord => ?_)
  refine Ret.bind (Ret.mapM_flatten (good := fun n => n.eval (assign P (colours P)) = true)
    (fun r hr => cutStmts_ret P (colours P) r (hS.k1 r (List.mem_range.mp hr)) (hS.k2 r (List.mem_range.mp hr))))
    (fun cuts hcuts => ?_)
  refine Ret.bind (Ret.mapM_flatten (good := fun n => n.eval (assign P (colours P)) = true)
    (fun t _ => triStmts_ret P (colours P) (colours_ok P hS) t)) (fun tri htri => ?_)
  refine Ret.pure (fun n hn => ?_)
  simp only [List.mem_append] at hn
  rcases hn with (h | h) | h
  · exact hord n h
  · exact hcuts n h
  · exact htri n h

end Thrackle
