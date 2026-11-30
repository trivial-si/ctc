/-
Small integers: the class `I` of `thrackle/boolexpr.py`.

A small integer is a list of pairs (value, condition).  Under an assignment the condition of
exactly one value is true (`IExpr.Is`).  The operations build the conditions in the same order as
the Python program.
-/
import ThrackleFormula.Expr

namespace Thrackle

abbrev IExpr := List (Int × Node)

namespace IExpr

/-- `d.get(v, FALSE)` -/
def get (x : IExpr) (v : Int) : Node := (x.lookup v).getD ff

def has (x : IExpr) (v : Int) : Bool := x.any (fun p => p.1 == v)

/-- `d[v] = c`: the value is replaced where the key is, or the pair is put at the end. -/
def set (x : IExpr) (v : Int) (c : Node) : IExpr :=
  if x.has v then x.map (fun p => if p.1 == v then (v, c) else p) else x ++ [(v, c)]

/-- `I.__init__`: conditions that are the constant "false" are dropped. -/
def clean (x : IExpr) : IExpr := x.filter (fun p => !p.2.isFalse)

/-- Every condition has the truth value that `f` gives to its key, and `f` is false off the keys. -/
def Sem (σ : Var → Bool) (x : IExpr) (f : Int → Bool) : Prop :=
  (∀ p ∈ x, p.2.eval σ = f p.1) ∧ (∀ k, x.has k = false → f k = false)

/-- Under `σ` the small integer has the value `a`. -/
def Is (σ : Var → Bool) (x : IExpr) (a : Int) : Prop := Sem σ x (fun k => decide (k = a))

theorem mem_of_lookup : ∀ {x : IExpr} {k : Int} {c : Node}, x.lookup k = some c → (k, c) ∈ x
  | [], _, _, h => by simp at h
  | (v, d) :: x, k, c, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hkv
      have : k = v := by simpa using hkv
      simp at h; simp [h, this]
    · exact List.mem_cons_of_mem _ (mem_of_lookup h)

theorem has_of_lookup_none : ∀ {x : IExpr} {k : Int}, x.lookup k = none → x.has k = false
  | [], _, _ => by simp [has]
  | (v, d) :: x, k, h => by
    simp only [List.lookup] at h
    split at h
    · simp at h
    · rename_i hkv
      have ih := has_of_lookup_none h
      have : (v == k) = false := by
        have : ¬ k = v := by simpa using hkv
        simpa using fun h' => this h'.symm
      simp only [has, List.any_cons] at ih ⊢
      simp [ih, this]

theorem mem_of_has {x : IExpr} {k : Int} (h : x.has k = true) : ∃ c, (k, c) ∈ x := by
  simp only [has, List.any_eq_true] at h
  obtain ⟨⟨v, c⟩, hp, hv⟩ := h
  have : v = k := by simpa using hv
  exact ⟨c, this ▸ hp⟩

theorem has_of_mem {x : IExpr} {k : Int} {c : Node} (h : (k, c) ∈ x) : x.has k = true := by
  simp only [has, List.any_eq_true]
  exact ⟨(k, c), h, by simp⟩

theorem Sem.nil (σ : Var → Bool) : Sem σ [] (fun _ => false) := ⟨by simp, by simp⟩

theorem Sem.congr {σ : Var → Bool} {x : IExpr} {f g : Int → Bool} (h : Sem σ x f) (hfg : ∀ k, f k = g k) :
    Sem σ x g := by
  have : f = g := funext hfg
  rw [← this]; exact h

theorem Sem.get {σ : Var → Bool} {x : IExpr} {f : Int → Bool} (h : Sem σ x f) (k : Int) :
    (x.get k).eval σ = f k := by
  unfold IExpr.get
  cases hl : x.lookup k with
  | none => simp [ff, h.2 k (has_of_lookup_none hl)]
  | some c => simpa using h.1 (k, c) (mem_of_lookup hl)

theorem has_map_set (x : IExpr) (v : Int) (c : Node) (k : Int) :
    IExpr.has (x.map (fun p => if p.1 == v then (v, c) else p)) k = IExpr.has x k := by
  unfold IExpr.has
  rw [List.any_map]
  congr 1
  funext p
  by_cases hp : p.1 = v <;> simp [hp]

theorem Sem.set {σ : Var → Bool} {x : IExpr} {f : Int → Bool} (h : Sem σ x f) (v : Int) (c : Node) :
    Sem σ (x.set v c) (fun k => if k = v then c.eval σ else f k) := by
  unfold IExpr.set
  by_cases hv : x.has v = true
  · rw [if_pos hv]
    refine ⟨fun p hp => ?_, fun k hk => ?_⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      by_cases hqv : q.1 = v
      · simp [hqv]
      · simp [hqv, h.1 q hq]
    · rw [has_map_set] at hk
      have : k ≠ v := fun e => by rw [e, hv] at hk; simp at hk
      simp [this, h.2 k hk]
  · rw [if_neg hv]
    have hv' : x.has v = false := by simpa using hv
    refine ⟨fun p hp => ?_, fun k hk => ?_⟩
    · rcases List.mem_append.mp hp with hp | hp
      · have : p.1 ≠ v := fun e => by
          have := has_of_mem (x := x) (k := p.1) (c := p.2) hp
          rw [e, hv'] at this; simp at this
        simp [this, h.1 p hp]
      · have : p = (v, c) := by simpa using hp
        simp [this]
    · simp only [has, List.any_append, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff] at hk
      have hkv : k ≠ v := fun e => by simp [e] at hk
      simp [hkv, h.2 k hk.1]

theorem Sem.clean {σ : Var → Bool} {x : IExpr} {f : Int → Bool} (h : Sem σ x f) : Sem σ x.clean f := by
  refine ⟨fun p hp => h.1 p (List.mem_filter.mp hp).1, fun k hk => ?_⟩
  by_cases hx : x.has k = true
  · obtain ⟨c, hc⟩ := mem_of_has hx
    have hf : c.isFalse = true := by
      cases hcf : c.isFalse with
      | true => rfl
      | false =>
        have : (k, c) ∈ x.clean := List.mem_filter.mpr ⟨hc, by simp [hcf]⟩
        rw [has_of_mem this] at hk; simp at hk
    have := h.1 (k, c) hc
    simpa [Node.eval_of_isFalse hf] using this.symm
  · exact h.2 k (by simpa using hx)

/-- A key whose condition is true is present. -/
theorem Is.has {σ : Var → Bool} {x : IExpr} {a : Int} (h : Is σ x a) : x.has a = true := by
  cases hx : x.has a with
  | true => rfl
  | false => have := h.2 a hx; simp at this

theorem Is.any_key {σ : Var → Bool} {x : IExpr} {a : Int} (h : Is σ x a) (k : Int) :
    x.any (fun p => decide (p.1 = k) && p.2.eval σ) = decide (k = a) := by
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨p, hp, hk, he⟩
    have := h.1 p hp
    rw [he] at this
    have : p.1 = a := by simpa using this.symm
    rw [← hk, this]
  · intro hk
    obtain ⟨c, hc⟩ := mem_of_has h.has
    exact ⟨(a, c), hc, hk.symm, by simpa using h.1 (a, c) hc⟩

/-- `IntVal(c)` -/
def ofInt (c : Int) : IExpr := clean [(c, tt)]

theorem ofInt_is (σ : Var → Bool) (c : Int) : Is σ (ofInt c) c := by
  apply Sem.clean
  refine ⟨fun p hp => ?_, fun k hk => ?_⟩
  · have : p = (c, tt) := by simpa using hp
    simp [this, tt]
  · have : c ≠ k := by simpa [has] using hk
    simpa using fun h => this h.symm

/-- `x.d.get(v, FALSE)`: the condition "x = v". -/
theorem Is.get {σ : Var → Bool} {x : IExpr} {a : Int} (h : Is σ x a) (v : Int) :
    (x.get v).eval σ = decide (v = a) := Sem.get h v

/-- `out[k] = Or(out.get(k, FALSE), n)` -/
def accum (out : IExpr) (k : Int) (n : Node) : M IExpr := do
  let o ← mkOr [out.get k, n]
  pure (out.set k o)

theorem accum_ret {σ : Var → Bool} {out : IExpr} {f : Int → Bool} (h : Sem σ out f) (k : Int) (n : Node) :
    Ret (accum out k n) (fun out' => Sem σ out' (fun j => if j = k then (f k || n.eval σ) else f j)) := by
  unfold accum
  refine Ret.bind (mkOr_ret σ [out.get k, n]) (fun o ho => ?_)
  refine Ret.pure ?_
  refine (h.set k o).congr (fun j => ?_)
  by_cases hj : j = k
  · simp [hj, ho, h.get k]
  · simp [hj]

/-- A loop of steps `out[key q] = Or(out.get(key q, FALSE), t)` where `t` has the truth value `val q`. -/
theorem foldlM_accum {σ : Var → Bool} {β : Type} (step : IExpr → β → M IExpr) (key : β → Int) (val : β → Bool)
    (hstep : ∀ (out : IExpr) (f : Int → Bool) (q : β), Sem σ out f →
      Ret (step out q) (fun out' => Sem σ out' (fun j => if j = key q then (f (key q) || val q) else f j))) :
    ∀ (L : List β) (out : IExpr) (f : Int → Bool), Sem σ out f →
      Ret (L.foldlM step out) (fun out' => Sem σ out' (fun k => f k || L.any (fun q => decide (key q = k) && val q)))
  | [], out, f, h => by
      rw [List.foldlM_nil]; exact Ret.pure (h.congr (by simp))
  | q :: L, out, f, h => by
      rw [List.foldlM_cons]
      refine Ret.bind (hstep out f q h) (fun out1 h1 => ?_)
      refine (foldlM_accum step key val hstep L out1 _ h1).mono (fun out' h' => h'.congr (fun k => ?_))
      by_cases hk : key q = k
      · subst hk; simp [Bool.or_assoc]
      · have : ¬ k = key q := fun e => hk e.symm
        simp [hk, this]

/-! ### Sum -/

def addStep (out : IExpr) (q : (Int × Node) × (Int × Node)) : M IExpr := do
  let t ← mkAnd [q.1.2, q.2.2]
  accum out (q.1.1 + q.2.1) t

/-- `I.__add__` -/
def add (x o : IExpr) : M IExpr := do
  let out ← (x.flatMap (fun p => o.map (fun q => (p, q)))).foldlM addStep []
  pure out.clean

theorem add_ret {σ : Var → Bool} {x o : IExpr} {a b : Int} (hx : Is σ x a) (ho : Is σ o b) :
    Ret (add x o) (fun r => Is σ r (a + b)) := by
  unfold add
  have hstep : ∀ (out : IExpr) (f : Int → Bool) (q : (Int × Node) × (Int × Node)), Sem σ out f →
      Ret (addStep out q) (fun out' => Sem σ out' (fun j => if j = q.1.1 + q.2.1 then
        (f (q.1.1 + q.2.1) || (q.1.2.eval σ && q.2.2.eval σ)) else f j)) := by
    intro out f q h
    unfold addStep
    refine Ret.bind (mkAnd_ret σ [q.1.2, q.2.2]) (fun t ht => ?_)
    refine (accum_ret h _ t).mono (fun out' h' => h'.congr (fun j => ?_))
    simp [ht]
  refine Ret.bind (foldlM_accum addStep (fun q => q.1.1 + q.2.1) (fun q => q.1.2.eval σ && q.2.2.eval σ) hstep _ [] _
    (Sem.nil σ)) (fun out hout => ?_)
  refine Ret.pure (hout.clean.congr (fun k => ?_))
  rw [Bool.false_or, Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_flatMap, List.mem_map, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨q, ⟨p, hp, q', hq', rfl⟩, hk, he1, he2⟩
    have h1 := hx.1 p hp
    have h2 := ho.1 q' hq'
    simp only at he1 he2 hk
    rw [he1] at h1; rw [he2] at h2
    have h1' : p.1 = a := by simpa using h1.symm
    have h2' : q'.1 = b := by simpa using h2.symm
    rw [← hk, h1', h2']
  · intro hk
    obtain ⟨c, hc⟩ := mem_of_has hx.has
    obtain ⟨d, hd⟩ := mem_of_has ho.has
    refine ⟨((a, c), (b, d)), ⟨(a, c), hc, (b, d), hd, rfl⟩, hk.symm, ?_, ?_⟩
    · simpa using hx.1 (a, c) hc
    · simpa using ho.1 (b, d) hd

/-- `Sum(terms)` -/
def sum (terms : List IExpr) : M IExpr := terms.foldlM add (ofInt 0)

theorem foldlM_add_ret {σ : Var → Bool} : ∀ {terms : List IExpr} {vals : List Int} {acc : IExpr} {a : Int},
    All2 (Is σ) terms vals → Is σ acc a → Ret (terms.foldlM add acc) (fun r => Is σ r (a + vals.sum))
  | [], _, acc, a, .nil, h => by
      rw [List.foldlM_nil]; exact Ret.pure (by simpa using h)
  | t :: terms, _, acc, a, .cons (b := v) (bs := vals) ht hts, h => by
      rw [List.foldlM_cons]
      refine Ret.bind (add_ret h ht) (fun acc' h' => ?_)
      refine (foldlM_add_ret hts h').mono (fun r hr => ?_)
      simpa [Int.add_assoc] using hr

theorem sum_ret {σ : Var → Bool} {terms : List IExpr} {vals : List Int} (h : All2 (Is σ) terms vals) :
    Ret (sum terms) (fun r => Is σ r vals.sum) :=
  (foldlM_add_ret h (ofInt_is σ 0)).mono (fun r hr => by simpa using hr)

/-! ### If -/

def iteStepT (c : Node) (out : IExpr) (p : Int × Node) : M IExpr := do
  let t ← mkAnd [c, p.2]
  accum out p.1 t

def iteStepF (c : Node) (out : IExpr) (p : Int × Node) : M IExpr := do
  let nc ← mkNot c
  let t ← mkAnd [nc, p.2]
  accum out p.1 t

/-- `If(c, a, b)` for small integers -/
def ite (c : Node) (a b : IExpr) : M IExpr := do
  let out ← a.foldlM (iteStepT c) []
  let out ← b.foldlM (iteStepF c) out
  pure out.clean

theorem ite_ret {σ : Var → Bool} {c : Node} {a b : IExpr} {va vb : Int} (ha : Is σ a va) (hb : Is σ b vb) :
    Ret (ite c a b) (fun r => Is σ r (if c.eval σ then va else vb)) := by
  unfold ite
  have hT : ∀ (out : IExpr) (f : Int → Bool) (p : Int × Node), Sem σ out f →
      Ret (iteStepT c out p) (fun out' => Sem σ out' (fun j => if j = p.1 then
        (f p.1 || (c.eval σ && p.2.eval σ)) else f j)) := by
    intro out f p h
    unfold iteStepT
    refine Ret.bind (mkAnd_ret σ [c, p.2]) (fun t ht => ?_)
    refine (accum_ret h _ t).mono (fun out' h' => h'.congr (fun j => ?_))
    simp [ht]
  have hF : ∀ (out : IExpr) (f : Int → Bool) (p : Int × Node), Sem σ out f →
      Ret (iteStepF c out p) (fun out' => Sem σ out' (fun j => if j = p.1 then
        (f p.1 || (!c.eval σ && p.2.eval σ)) else f j)) := by
    intro out f p h
    unfold iteStepF
    refine Ret.bind (mkNot_ret σ c) (fun nc hnc => ?_)
    refine Ret.bind (mkAnd_ret σ [nc, p.2]) (fun t ht => ?_)
    refine (accum_ret h _ t).mono (fun out' h' => h'.congr (fun j => ?_))
    simp [ht, hnc]
  refine Ret.bind (foldlM_accum (iteStepT c) (fun p => p.1) (fun p => c.eval σ && p.2.eval σ) hT a [] _ (Sem.nil σ))
    (fun out1 h1 => ?_)
  refine Ret.bind (foldlM_accum (iteStepF c) (fun p => p.1) (fun p => !c.eval σ && p.2.eval σ) hF b out1 _ h1)
    (fun out2 h2 => ?_)
  refine Ret.pure (h2.clean.congr (fun k => ?_))
  have ea := ha.any_key k
  have eb := hb.any_key k
  cases hc : c.eval σ
  · have : (a.any fun q => decide (q.1 = k) && (false && q.2.eval σ)) = false := by simp
    simp only [this, Bool.or_false, Bool.false_or, Bool.not_false, Bool.true_and]
    simpa using eb
  · have : (b.any fun q => decide (q.1 = k) && (!true && q.2.eval σ)) = false := by simp
    simp only [this, Bool.or_false, Bool.false_or, Bool.true_and]
    simpa using ea

/-! ### Multiplication by a constant, and equality -/

/-- `I.__mul__` with an integer -/
def mulConst (x : IExpr) (k : Int) : IExpr :=
  IExpr.clean (x.foldl (fun (out : IExpr) (p : Int × Node) => IExpr.set out (p.1 * k) p.2) ([] : IExpr))

theorem foldl_set_sem {σ : Var → Bool} {a k : Int} (hk : k ≠ 0) :
    ∀ (L : IExpr) (out : IExpr) (g : Int → Bool), (∀ p ∈ L, p.2.eval σ = decide (p.1 = a)) → Sem σ out g →
      Sem σ (L.foldl (fun (out : IExpr) (p : Int × Node) => IExpr.set out (p.1 * k) p.2) out)
        (fun j => if L.any (fun p => decide (p.1 * k = j)) then decide (j = a * k) else g j)
  | [], out, g, _, h => by simpa using h
  | p :: L, out, g, hL, h => by
      rw [List.foldl_cons]
      have h1 := h.set (p.1 * k) p.2
      refine (foldl_set_sem hk L _ _ (fun q hq => hL q (by simp [hq])) h1).congr (fun j => ?_)
      have hp := hL p (by simp)
      by_cases hLj : L.any (fun p => decide (p.1 * k = j)) = true
      · simp [hLj]
      · have hLj' : L.any (fun p => decide (p.1 * k = j)) = false := by simpa using hLj
        simp only [hLj', List.any_cons, Bool.or_false, if_false, Bool.false_eq_true]
        by_cases hj : j = p.1 * k
        · subst hj
          have : (p.1 * k = a * k) ↔ p.1 = a := ⟨fun e => Int.eq_of_mul_eq_mul_right hk e, fun e => by rw [e]⟩
          simp [hp, this]
        · have : ¬ p.1 * k = j := fun e => hj e.symm
          simp [hj, this]

theorem mulConst_is {σ : Var → Bool} {x : IExpr} {a : Int} (h : Is σ x a) {k : Int} (hk : k ≠ 0) :
    Is σ (mulConst x k) (a * k) := by
  unfold mulConst
  refine (foldl_set_sem hk x [] _ h.1 (Sem.nil σ)).clean.congr (fun j => ?_)
  by_cases hj : x.any (fun p => decide (p.1 * k = j)) = true
  · simp [hj]
  · have hj' : x.any (fun p => decide (p.1 * k = j)) = false := by simpa using hj
    simp only [hj', if_false, Bool.false_eq_true]
    symm; rw [decide_eq_false_iff_not]
    intro e
    obtain ⟨c, hc⟩ := mem_of_has h.has
    have := List.any_eq_false.mp hj' (a, c) hc
    simp [e] at this

/-- `x == o` for small integers -/
def eqI (x o : IExpr) : M Node := do
  let ts ← (x.filter (fun p => o.has p.1)).mapM (fun p => mkAnd [p.2, o.get p.1])
  mkOr ts

theorem any_of_all2 {α : Type} {σ : Var → Bool} {g : α → Bool} : ∀ {L : List α} {ts : List Node},
    All2 (fun p t => t.eval σ = g p) L ts → ts.any (Node.eval σ) = L.any g
  | [], _, .nil => rfl
  | _ :: _, _, .cons h hs => by simp [h, any_of_all2 hs]

theorem eqI_ret {σ : Var → Bool} {x o : IExpr} {a b : Int} (hx : Is σ x a) (ho : Is σ o b) :
    Ret (eqI x o) (fun n => n.eval σ = decide (a = b)) := by
  unfold eqI
  refine Ret.bind (Ret.mapM (Q := fun p t => t.eval σ = (p.2.eval σ && (o.get p.1).eval σ))
    (fun p _ => (mkAnd_ret σ [p.2, o.get p.1]).mono (fun t ht => by simp [ht]))) (fun ts hts => ?_)
  refine (mkOr_ret σ ts).mono (fun n hn => ?_)
  rw [hn, any_of_all2 hts, Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨p, ⟨hp, _⟩, he1, he2⟩
    have h1 := hx.1 p hp
    rw [he1] at h1
    have h1' : p.1 = a := by simpa using h1.symm
    rw [ho.get p.1] at he2
    have h2' : p.1 = b := by simpa using he2
    rw [← h1', h2']
  · intro hab
    obtain ⟨c, hc⟩ := mem_of_has hx.has
    refine ⟨(a, c), ⟨hc, by simpa [hab] using ho.has⟩, by simpa using hx.1 (a, c) hc, ?_⟩
    rw [ho.get a]; simpa using hab

end IExpr

end Thrackle
