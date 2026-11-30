/-
From expressions to clauses: the Lean counterpart of the class `CNF` of `thrackle/boolexpr.py`.

Every constant, unknown, "and" and "xor" that occurs gets a variable, numbered in the order in which
the Python program numbers them; a negation is the negated literal.  `Cnf.rev` remembers the node of
every variable.  The table `cache` (number of a node -> its variable) is only a shortcut: a variable
found there is used only if `rev` says that it belongs to the very node that is asked for.

Main result (`Cnf.ofStatements_sat`): an assignment of the unknowns that makes all statements true
gives a solution of the formula, in which every variable has the truth value of its node.
-/
import ThrackleFormula.Expr

namespace Thrackle

structure Cnf where
  /-- the number of variables -/
  nv : Nat := 0
  /-- number of a node -> its variable (a shortcut, checked against `rev` when used) -/
  cache : Std.HashMap Nat Nat := {}
  /-- the node of the variable `v` is `rev[v - 1]` -/
  rev : Array Node := #[]
  clauses : Array (List Int) := #[]

namespace Cnf

/-- The variable of a node, if it has one. -/
def lookup (c : Cnf) (n : Node) : Option Nat :=
  match c.cache[n.id]? with
  | some v => if v ≥ 1 ∧ c.rev[v - 1]? == some n then some v else none
  | none => none

/-- A new variable for the node `n`. -/
def fresh (c : Cnf) (n : Node) : Nat × Cnf :=
  (c.rev.size + 1, { c with nv := c.rev.size + 1, cache := c.cache.insert n.id (c.rev.size + 1), rev := c.rev.push n })

def addMany (c : Cnf) (cls : List (List Int)) : Cnf := { c with clauses := c.clauses ++ cls.toArray }

mutual
/-- `CNF.lit`: the literal of a node; new variables and their defining clauses are added. -/
def lit (n : Node) (c : Cnf) : Int × Cnf :=
  match n with
  | .not _ a => (-(lit a c).1, (lit a c).2)
  | .const i b =>
    match c.lookup (.const i b) with
    | some v => (v, c)
    | none =>
      let p := c.fresh (.const i b)
      (p.1, p.2.addMany [[if b then (p.1 : Int) else -(p.1 : Int)]])
  | .var i x =>
    match c.lookup (.var i x) with
    | some v => (v, c)
    | none => let p := c.fresh (.var i x); (p.1, p.2)
  | .and i as =>
    match c.lookup (.and i as) with
    | some v => (v, c)
    | none =>
      let p := c.fresh (.and i as)
      let r := lits as p.2
      (p.1, r.2.addMany (r.1.map (fun l => [-(p.1 : Int), l]) ++ [(p.1 : Int) :: r.1.map (fun l => -l)]))
  | .xor i a b =>
    match c.lookup (.xor i a b) with
    | some v => (v, c)
    | none =>
      let p := c.fresh (.xor i a b)
      let ra := lit a p.2
      let rb := lit b ra.2
      (p.1, rb.2.addMany [[-(p.1 : Int), ra.1, rb.1], [-(p.1 : Int), -ra.1, -rb.1], [(p.1 : Int), -ra.1, rb.1],
        [(p.1 : Int), ra.1, -rb.1]])
def lits (ns : List Node) (c : Cnf) : List Int × Cnf :=
  match ns with
  | [] => ([], c)
  | n :: ns => ((lit n c).1 :: (lits ns (lit n c).2).1, (lits ns (lit n c).2).2)
end

mutual
/-- `CNF.assert_true`: the clauses that say that the node is true. -/
def assertTrue (n : Node) (c : Cnf) : Cnf :=
  match n with
  | .const _ true => c
  | .and _ as => assertAll as c
  | .not _ (.and _ as) => (lits as c).2.addMany [(lits as c).1.map (fun l => -l)]
  | n => (lit n c).2.addMany [[(lit n c).1]]
def assertAll (ns : List Node) (c : Cnf) : Cnf :=
  match ns with
  | [] => c
  | n :: ns => assertAll ns (assertTrue n c)
end

/-- The formula of a list of statements. -/
def ofStatements (stmts : List Node) : Cnf := stmts.foldl (fun c n => assertTrue n c) {}

/-- The text of the formula in the DIMACS format, as `thrackle/formula.py` writes it. -/
def dimacs (c : Cnf) : String := Id.run do
  let mut s := s!"p cnf {c.nv} {c.clauses.size}\n"
  for cl in c.clauses do
    for l in cl do
      s := s ++ toString l ++ " "
    s := s ++ "0\n"
  return s

/-! ### Solutions -/

/-- The truth value of a literal under an assignment of the variables. -/
def litVal (τ : Nat → Bool) (l : Int) : Bool := if l > 0 then τ l.natAbs else !(τ l.natAbs)

def clauseVal (τ : Nat → Bool) (cl : List Int) : Bool := cl.any (litVal τ)

/-- The assignment satisfies all clauses. -/
def Sat (τ : Nat → Bool) (c : Cnf) : Prop := ∀ cl ∈ c.clauses, clauseVal τ cl = true

/-- Every variable has the truth value of its node. -/
def model (σ : Var → Bool) (rev : Array Node) (v : Nat) : Bool :=
  match rev[v - 1]? with
  | some n => n.eval σ
  | none => false

/-- `R` knows the node of every variable that `rev` knows. -/
def Ext (rev R : Array Node) : Prop := ∀ (i : Nat) (n : Node), rev[i]? = some n → R[i]? = some n

theorem Ext.refl (rev : Array Node) : Ext rev rev := fun _ _ h => h

theorem Ext.trans {a b c : Array Node} (h1 : Ext a b) (h2 : Ext b c) : Ext a c := fun i n h => h2 i n (h1 i n h)

theorem Ext.push (rev : Array Node) (n : Node) : Ext rev (rev.push n) := by
  intro i m h
  have hi : i < rev.size := by
    by_cases hi : i < rev.size
    · exact hi
    · simp [Array.getElem?_eq_none (Nat.le_of_not_lt hi)] at h
  rw [Array.getElem?_push]
  have : i ≠ rev.size := Nat.ne_of_lt hi
  simp [this, h]

/-- All clauses hold when every variable has the truth value of its node, now and after more
variables have been added. -/
def Inv (σ : Var → Bool) (c : Cnf) : Prop := ∀ R, Ext c.rev R → Sat (model σ R) c

theorem litVal_ofNat (τ : Nat → Bool) (v : Nat) (hv : v ≥ 1) : litVal τ (v : Int) = τ v := by
  have h1 : (v : Int) > 0 := by omega
  unfold litVal
  rw [if_pos h1, Int.natAbs_natCast]

theorem litVal_neg (τ : Nat → Bool) (l : Int) (hl : l ≠ 0) : litVal τ (-l) = !(litVal τ l) := by
  unfold litVal
  by_cases h : l > 0
  · have h' : ¬ (-l > 0) := by omega
    rw [if_neg h', if_pos h, Int.natAbs_neg]
  · have h' : -l > 0 := by omega
    rw [if_pos h', if_neg h, Int.natAbs_neg]; simp

theorem lookup_some {c : Cnf} {n : Node} {v : Nat} (h : c.lookup n = some v) : v ≥ 1 ∧ c.rev[v - 1]? = some n := by
  unfold lookup at h
  split at h
  · rename_i w _
    split at h
    · rename_i hw
      have : w = v := by simpa using h
      subst this
      exact ⟨hw.1, by simpa using hw.2⟩
    · simp at h
  · simp at h

theorem model_eq {σ : Var → Bool} {rev R : Array Node} {v : Nat} {n : Node} (h : rev[v - 1]? = some n)
    (hR : Ext rev R) : model σ R v = n.eval σ := by
  unfold model; rw [hR _ _ h]

theorem fresh_fst (c : Cnf) (n : Node) : (c.fresh n).1 = c.rev.size + 1 := rfl
theorem fresh_rev (c : Cnf) (n : Node) : (c.fresh n).2.rev = c.rev.push n := rfl
theorem fresh_clauses (c : Cnf) (n : Node) : (c.fresh n).2.clauses = c.clauses := rfl
theorem addMany_rev (c : Cnf) (cls : List (List Int)) : (c.addMany cls).rev = c.rev := rfl

theorem fresh_get (c : Cnf) (n : Node) : (c.fresh n).2.rev[(c.fresh n).1 - 1]? = some n := by
  simp [fresh]

theorem inv_fresh {σ : Var → Bool} {c : Cnf} (h : Inv σ c) (n : Node) : Inv σ (c.fresh n).2 := by
  intro R hR cl hcl
  exact h R ((Ext.push c.rev n).trans hR) cl hcl

theorem inv_addMany {σ : Var → Bool} {c : Cnf} {cls : List (List Int)} (h : Inv σ c)
    (hc : ∀ R, Ext c.rev R → ∀ cl ∈ cls, clauseVal (model σ R) cl = true) : Inv σ (c.addMany cls) := by
  intro R hR cl hcl
  have hcl' : cl ∈ c.clauses ∨ cl ∈ cls := by
    simpa [addMany] using hcl
  rcases hcl' with h1 | h1
  · exact h R hR cl h1
  · exact hc R hR cl h1

/-- What `lit` does: the variables keep their nodes, the literal is not 0 and has the truth value of
the node, and the clauses still hold. -/
structure LitSpec (σ : Var → Bool) (n : Node) (c : Cnf) (r : Int × Cnf) : Prop where
  ext : Ext c.rev r.2.rev
  ne : r.1 ≠ 0
  val : ∀ R, Ext r.2.rev R → litVal (model σ R) r.1 = n.eval σ
  inv : Inv σ c → Inv σ r.2

structure LitsSpec (σ : Var → Bool) (ns : List Node) (c : Cnf) (r : List Int × Cnf) : Prop where
  ext : Ext c.rev r.2.rev
  ne : ∀ l ∈ r.1, l ≠ 0
  val : ∀ R, Ext r.2.rev R → r.1.map (litVal (model σ R)) = ns.map (Node.eval σ)
  inv : Inv σ c → Inv σ r.2

theorem litSpec_hit {σ : Var → Bool} {n : Node} {c : Cnf} {v : Nat} (h : c.lookup n = some v) :
    LitSpec σ n c ((v : Int), c) := by
  obtain ⟨hv, hn⟩ := lookup_some h
  exact ⟨Ext.refl _, by omega, fun R hR => by rw [litVal_ofNat _ _ hv, model_eq hn hR], fun h => h⟩

theorem all_of_map_eq {τ : Nat → Bool} {σ : Var → Bool} : ∀ {ls : List Int} {as : List Node},
    ls.map (litVal τ) = as.map (Node.eval σ) → ls.all (litVal τ) = as.all (Node.eval σ)
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | l :: ls, a :: as, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      simp [h.1, all_of_map_eq h.2]

mutual
theorem lit_spec (σ : Var → Bool) : ∀ (n : Node) (c : Cnf), LitSpec σ n c (lit n c)
  | .not i a, c => by
      have ih := lit_spec σ a c
      rw [lit]
      exact ⟨ih.ext, by simpa using ih.ne, fun R hR => by rw [litVal_neg _ _ ih.ne, ih.val R hR]; simp, ih.inv⟩
  | .const i b, c => by
      rw [lit]
      split
      · rename_i v h; exact litSpec_hit h
      · have hv : (c.fresh (.const i b)).1 ≥ 1 := by simp [fresh]
        refine ⟨by simpa [addMany_rev, fresh_rev] using Ext.push c.rev _, by simp [fresh]; omega, fun R hR => ?_, fun h => ?_⟩
        · rw [litVal_ofNat _ _ hv, model_eq (fresh_get c _) hR]
        · refine inv_addMany (inv_fresh h _) (fun R hR cl hcl => ?_)
          have hm : model σ R (c.fresh (.const i b)).1 = b := by rw [model_eq (fresh_get c _) hR]; simp
          have : cl = [if b then ((c.fresh (.const i b)).1 : Int) else -((c.fresh (.const i b)).1 : Int)] := by simpa using hcl
          subst this
          cases b
          · have hne : ((c.fresh (.const i false)).1 : Int) ≠ 0 := by omega
            simp [clauseVal, litVal_neg _ _ hne, litVal_ofNat _ _ hv, hm]
          · simp [clauseVal, litVal_ofNat _ _ hv, hm]
  | .var i x, c => by
      rw [lit]
      split
      · rename_i v h; exact litSpec_hit h
      · have hv : (c.fresh (.var i x)).1 ≥ 1 := by simp [fresh]
        exact ⟨by simpa [fresh_rev] using Ext.push c.rev _, by simp [fresh]; omega,
          fun R hR => by rw [litVal_ofNat _ _ hv, model_eq (fresh_get c _) hR], fun h => inv_fresh h _⟩
  | .and i as, c => by
      rw [lit]
      split
      · rename_i v h; exact litSpec_hit h
      · have hv : (c.fresh (.and i as)).1 ≥ 1 := by simp [fresh]
        have ih := lits_spec σ as (c.fresh (.and i as)).2
        have hext : Ext c.rev (lits as (c.fresh (.and i as)).2).2.rev := (Ext.push c.rev _).trans (by simpa [fresh_rev] using ih.ext)
        have hget : ∀ R, Ext (lits as (c.fresh (.and i as)).2).2.rev R →
            model σ R (c.fresh (.and i as)).1 = as.all (Node.eval σ) := by
          intro R hR
          rw [model_eq (fresh_get c _) (ih.ext.trans hR)]; simp
        refine ⟨by simpa [addMany_rev] using hext, by simp [fresh]; omega, fun R hR => ?_, fun h => ?_⟩
        · rw [litVal_ofNat _ _ hv, hget R (by simpa [addMany_rev] using hR)]; simp
        · refine inv_addMany (ih.inv (inv_fresh h _)) (fun R hR cl hcl => ?_)
          have hm := hget R hR
          have hvals := all_of_map_eq (ih.val R hR)
          have hne : ((c.fresh (.and i as)).1 : Int) ≠ 0 := by omega
          rcases List.mem_append.mp hcl with hcl | hcl
          · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hcl
            simp only [clauseVal, List.any_cons, List.any_nil, Bool.or_false, litVal_neg _ _ hne, litVal_ofNat _ _ hv, hm]
            cases hall : as.all (Node.eval σ)
            · simp
            · rw [← hvals] at hall
              simp [List.all_eq_true.mp hall l hl]
          · have : cl = ((c.fresh (.and i as)).1 : Int) :: (lits as (c.fresh (.and i as)).2).1.map (fun l => -l) := by simpa using hcl
            subst this
            simp only [clauseVal, List.any_cons, litVal_ofNat _ _ hv, hm]
            cases hall : as.all (Node.eval σ)
            · rw [← hvals, List.all_eq_false] at hall
              obtain ⟨l, hl, hlv⟩ := hall
              simp only [Bool.false_or, List.any_map, List.any_eq_true]
              exact ⟨l, hl, by simp [litVal_neg _ _ (ih.ne l hl), hlv]⟩
            · simp
  | .xor i a b, c => by
      rw [lit]
      split
      · rename_i v h; exact litSpec_hit h
      · have hv : (c.fresh (.xor i a b)).1 ≥ 1 := by simp [fresh]
        have iha := lit_spec σ a (c.fresh (.xor i a b)).2
        have ihb := lit_spec σ b (lit a (c.fresh (.xor i a b)).2).2
        have hext : Ext c.rev (lit b (lit a (c.fresh (.xor i a b)).2).2).2.rev :=
          (Ext.push c.rev _).trans ((by simpa [fresh_rev] using iha.ext : Ext (c.rev.push _) _).trans ihb.ext)
        have hget : ∀ R, Ext (lit b (lit a (c.fresh (.xor i a b)).2).2).2.rev R →
            model σ R (c.fresh (.xor i a b)).1 = (a.eval σ != b.eval σ) := by
          intro R hR
          rw [model_eq (fresh_get c _) ((iha.ext.trans ihb.ext).trans hR)]; simp
        refine ⟨by simpa [addMany_rev] using hext, by simp [fresh]; omega, fun R hR => ?_, fun h => ?_⟩
        · rw [litVal_ofNat _ _ hv, hget R (by simpa [addMany_rev] using hR)]; simp
        · refine inv_addMany (ihb.inv (iha.inv (inv_fresh h _))) (fun R hR cl hcl => ?_)
          have hm := hget R hR
          have ha := iha.val R (ihb.ext.trans hR)
          have hb := ihb.val R hR
          have hne : ((c.fresh (.xor i a b)).1 : Int) ≠ 0 := by omega
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
          rcases hcl with rfl | rfl | rfl | rfl <;>
            simp only [clauseVal, List.any_cons, List.any_nil, Bool.or_false, litVal_neg _ _ hne, litVal_neg _ _ iha.ne,
              litVal_neg _ _ ihb.ne, litVal_ofNat _ _ hv, hm, ha, hb] <;>
            cases a.eval σ <;> cases b.eval σ <;> rfl
theorem lits_spec (σ : Var → Bool) : ∀ (ns : List Node) (c : Cnf), LitsSpec σ ns c (lits ns c)
  | [], c => by
      rw [lits]; exact ⟨Ext.refl _, by simp, fun _ _ => rfl, fun h => h⟩
  | n :: ns, c => by
      have ih1 := lit_spec σ n c
      have ih2 := lits_spec σ ns (lit n c).2
      rw [lits]
      refine ⟨ih1.ext.trans ih2.ext, ?_, fun R hR => ?_, fun h => ih2.inv (ih1.inv h)⟩
      · intro l hl
        rcases List.mem_cons.mp hl with rfl | hl
        · exact ih1.ne
        · exact ih2.ne l hl
      · simp only [List.map_cons]
        rw [ih1.val R (ih2.ext.trans hR), ih2.val R hR]
end

/-- What `assertTrue` does: if the node is true, the clauses still hold. -/
structure AssertSpec (σ : Var → Bool) (c c' : Cnf) (truth : Prop) : Prop where
  ext : Ext c.rev c'.rev
  inv : truth → Inv σ c → Inv σ c'

theorem assert_lit (σ : Var → Bool) (n : Node) (c : Cnf) :
    AssertSpec σ c ((lit n c).2.addMany [[(lit n c).1]]) (n.eval σ = true) := by
  have h := lit_spec σ n c
  refine ⟨by simpa [addMany_rev] using h.ext, fun ht hi => inv_addMany (h.inv hi) (fun R hR cl hcl => ?_)⟩
  have : cl = [(lit n c).1] := by simpa using hcl
  subst this
  simp [clauseVal, h.val R hR, ht]

mutual
theorem assertTrue_spec (σ : Var → Bool) : ∀ (n : Node) (c : Cnf), AssertSpec σ c (assertTrue n c) (n.eval σ = true)
  | .const i true, c => by rw [assertTrue]; exact ⟨Ext.refl _, fun _ h => h⟩
  | .const i false, c => by
      rw [assertTrue]
      · exact assert_lit σ _ c
      all_goals (intros; simp_all)
  | .var i x, c => by
      rw [assertTrue]
      · exact assert_lit σ _ c
      all_goals (intros; simp_all)
  | .xor i a b, c => by
      rw [assertTrue]
      · exact assert_lit σ _ c
      all_goals (intros; simp_all)
  | .and i as, c => by
      rw [assertTrue]
      have h := assertAll_spec σ as c
      exact ⟨h.ext, fun ht hi => h.inv (by simpa using ht) hi⟩
  | .not i (.and j as), c => by
      rw [assertTrue]
      have h := lits_spec σ as c
      refine ⟨by simpa [addMany_rev] using h.ext, fun ht hi => inv_addMany (h.inv hi) (fun R hR cl hcl => ?_)⟩
      have : cl = (lits as c).1.map (fun l => -l) := by simpa using hcl
      subst this
      have hall : as.all (Node.eval σ) = false := by simpa using ht
      rw [← all_of_map_eq (h.val R hR), List.all_eq_false] at hall
      obtain ⟨l, hl, hlv⟩ := hall
      simp only [clauseVal, List.any_map, List.any_eq_true]
      exact ⟨l, hl, by simp [litVal_neg _ _ (h.ne l hl), hlv]⟩
  | .not i (.const j b), c => by
      rw [assertTrue]
      · exact assert_lit σ _ c
      all_goals (intros; simp_all)
  | .not i (.var j x), c => by
      rw [assertTrue]
      · exact assert_lit σ _ c
      all_goals (intros; simp_all)
  | .not i (.not j a), c => by
      rw [assertTrue]
      · exact assert_lit σ _ c
      all_goals (intros; simp_all)
  | .not i (.xor j a b), c => by
      rw [assertTrue]
      · exact assert_lit σ _ c
      all_goals (intros; simp_all)
theorem assertAll_spec (σ : Var → Bool) : ∀ (ns : List Node) (c : Cnf),
    AssertSpec σ c (assertAll ns c) (ns.all (Node.eval σ) = true)
  | [], c => by rw [assertAll]; exact ⟨Ext.refl _, fun _ h => h⟩
  | n :: ns, c => by
      rw [assertAll]
      have h1 := assertTrue_spec σ n c
      have h2 := assertAll_spec σ ns (assertTrue n c)
      refine ⟨h1.ext.trans h2.ext, fun ht hi => ?_⟩
      simp only [List.all_cons, Bool.and_eq_true] at ht
      exact h2.inv ht.2 (h1.inv ht.1 hi)
end

theorem foldl_assert_inv (σ : Var → Bool) : ∀ (stmts : List Node) (c : Cnf),
    (∀ n ∈ stmts, n.eval σ = true) → Inv σ c → Inv σ (stmts.foldl (fun c n => assertTrue n c) c)
  | [], _, _, h => h
  | n :: stmts, c, ht, h => by
      rw [List.foldl_cons]
      exact foldl_assert_inv σ stmts _ (fun m hm => ht m (by simp [hm]))
        ((assertTrue_spec σ n c).inv (ht n (by simp)) h)

/-- An assignment of the unknowns that makes all statements true gives a solution of the formula:
every variable gets the truth value of its node. -/
theorem ofStatements_sat (σ : Var → Bool) (stmts : List Node) (h : ∀ n ∈ stmts, n.eval σ = true) :
    Sat (model σ (ofStatements stmts).rev) (ofStatements stmts) := by
  have hinv : Inv σ (ofStatements stmts) :=
    foldl_assert_inv σ stmts {} h (fun R _ cl hcl => by simp at hcl)
  exact hinv _ (Ext.refl _)

def NoZero (c : Cnf) : Prop := ∀ cl ∈ c.clauses, ∀ l ∈ cl, l ≠ 0

theorem noZero_fresh {c : Cnf} (h : NoZero c) (n : Node) : NoZero (c.fresh n).2 := by
  intro cl hcl l hl
  rw [fresh_clauses] at hcl
  exact h cl hcl l hl

theorem noZero_addMany {c : Cnf} {cls : List (List Int)} (h : NoZero c)
    (hc : ∀ cl ∈ cls, ∀ l ∈ cl, l ≠ 0) : NoZero (c.addMany cls) := by
  intro cl hcl l hl
  have hcl' : cl ∈ c.clauses ∨ cl ∈ cls := by simpa [addMany] using hcl
  rcases hcl' with h1 | h1
  · exact h cl h1 l hl
  · exact hc cl h1 l hl

mutual
theorem lit_noZero : ∀ (n : Node) (c : Cnf), NoZero c → NoZero (lit n c).2
  | .not _ a, c, h => by rw [lit]; exact lit_noZero a c h
  | .const i b, c, h => by
      rw [lit]
      split
      · exact h
      · have hv : (c.fresh (.const i b)).1 ≠ 0 := by simp [fresh]
        refine noZero_addMany (noZero_fresh h _) (fun cl hcl l hl => ?_)
        have : cl = [if b then ((c.fresh (.const i b)).1 : Int) else -((c.fresh (.const i b)).1 : Int)] := by
          simpa using hcl
        subst this
        cases b <;> simp at hl <;> omega
  | .var i x, c, h => by
      rw [lit]
      split
      · exact h
      · exact noZero_fresh h _
  | .and i as, c, h => by
      rw [lit]
      split
      · exact h
      · have hp : (c.fresh (.and i as)).1 ≠ 0 := by simp [fresh]
        have hne := (lits_spec (fun _ => false) as (c.fresh (.and i as)).2).ne
        refine noZero_addMany (lits_noZero as _ (noZero_fresh h _)) (fun cl hcl l hl => ?_)
        rcases List.mem_append.mp hcl with hcl | hcl
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hcl
          have hx0 := hne x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> omega
        · have : cl = ((c.fresh (.and i as)).1 : Int) :: (lits as (c.fresh (.and i as)).2).1.map (fun x => -x) := by
            simpa using hcl
          subst this
          rcases List.mem_cons.mp hl with rfl | hl
          · omega
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
            have hx0 := hne x hx
            omega
  | .xor i a b, c, h => by
      rw [lit]
      split
      · exact h
      · have hp : (c.fresh (.xor i a b)).1 ≠ 0 := by simp [fresh]
        have ha0 := (lit_spec (fun _ => false) a (c.fresh (.xor i a b)).2).ne
        have hb0 := (lit_spec (fun _ => false) b (lit a (c.fresh (.xor i a b)).2).2).ne
        refine noZero_addMany (lit_noZero b _ (lit_noZero a _ (noZero_fresh h _))) (fun cl hcl l hl => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
        rcases hcl with rfl | rfl | rfl | rfl <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
          rcases hl with rfl | rfl | rfl <;> omega
theorem lits_noZero : ∀ (ns : List Node) (c : Cnf), NoZero c → NoZero (lits ns c).2
  | [], _, h => by rw [lits]; exact h
  | n :: ns, c, h => by rw [lits]; exact lits_noZero ns _ (lit_noZero n c h)
end

theorem assert_lit_noZero (n : Node) (c : Cnf) (h : NoZero c) : NoZero ((lit n c).2.addMany [[(lit n c).1]]) := by
  have hne := (lit_spec (fun _ => false) n c).ne
  refine noZero_addMany (lit_noZero n c h) (fun cl hcl l hl => ?_)
  have : cl = [(lit n c).1] := by simpa using hcl
  subst this
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  subst hl
  exact hne

mutual
theorem assertTrue_noZero : ∀ (n : Node) (c : Cnf), NoZero c → NoZero (assertTrue n c)
  | .const _ true, _, h => by rw [assertTrue]; exact h
  | .const _ false, c, h => by rw [assertTrue]; · exact assert_lit_noZero _ c h
                               all_goals (intros; simp_all)
  | .var _ _, c, h => by rw [assertTrue]; · exact assert_lit_noZero _ c h
                         all_goals (intros; simp_all)
  | .xor _ _ _, c, h => by rw [assertTrue]; · exact assert_lit_noZero _ c h
                           all_goals (intros; simp_all)
  | .and _ as, c, h => by rw [assertTrue]; exact assertAll_noZero as c h
  | .not _ (.and _ as), c, h => by
      rw [assertTrue]
      have hne := (lits_spec (fun _ => false) as c).ne
      refine noZero_addMany (lits_noZero as c h) (fun cl hcl l hl => ?_)
      have : cl = (lits as c).1.map (fun x => -x) := by simpa using hcl
      subst this
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
      have hx0 := hne x hx
      omega
  | .not _ (.const _ _), c, h => by rw [assertTrue]; · exact assert_lit_noZero _ c h
                                    all_goals (intros; simp_all)
  | .not _ (.var _ _), c, h => by rw [assertTrue]; · exact assert_lit_noZero _ c h
                                  all_goals (intros; simp_all)
  | .not _ (.not _ _), c, h => by rw [assertTrue]; · exact assert_lit_noZero _ c h
                                  all_goals (intros; simp_all)
  | .not _ (.xor _ _ _), c, h => by rw [assertTrue]; · exact assert_lit_noZero _ c h
                                    all_goals (intros; simp_all)
theorem assertAll_noZero : ∀ (ns : List Node) (c : Cnf), NoZero c → NoZero (assertAll ns c)
  | [], _, h => by rw [assertAll]; exact h
  | n :: ns, c, h => by rw [assertAll]; exact assertAll_noZero ns _ (assertTrue_noZero n c h)
end

theorem foldl_assert_noZero : ∀ (stmts : List Node) (c : Cnf),
    NoZero c → NoZero (stmts.foldl (fun c n => assertTrue n c) c)
  | [], _, h => h
  | n :: stmts, c, h => by
      rw [List.foldl_cons]
      exact foldl_assert_noZero stmts _ (assertTrue_noZero n c h)

theorem ofStatements_noZero (stmts : List Node) : NoZero (ofStatements stmts) :=
  foldl_assert_noZero stmts {} (fun cl hcl => by simp at hcl)

end Cnf

end Thrackle
