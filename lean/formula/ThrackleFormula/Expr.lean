/-
Boolean expressions with sharing: the Lean counterpart of `thrackle/boolexpr.py`.

An expression is a `Node`.  Every node carries the number `id` that the Python program gives it
(the order of creation), because the order of the parts of an "and" and of an "xor", and later the
numbering of the variables of the formula, depend on it.  The meaning of a node (`Node.eval`) does
not depend on the numbers.

Nodes are made by the functions `mkNot`, `mkAnd`, ... in the state monad `M`, whose state is the
table of the nodes made so far.  For each of them there is a theorem that says what the result
means, whatever the state is (`Ret`).  This is possible because every decision that matters for the
meaning is taken by comparing nodes, not numbers, and a node found in the table is used only after
it has been compared with the node that was asked for.
-/
import Std.Data.HashMap

namespace Thrackle

/-- Names of the unknowns of a formula. -/
inductive Var where
  /-- `sgn(e, f) = +1`, for independent edges `e < f` -/
  | s (e f : Nat)
  /-- `f <_e g`, for `f < g` in `I(e)` -/
  | o (e f g : Nat)
  /-- triangle `(u; e1, e2; r)`: the free colour of the edge `e` at its end `u` -/
  | st (u e1 e2 r e : Nat)
  /-- triangle `(u; e1, e2; r)`: the colour of the vertex `z` -/
  | cv (u e1 e2 r z : Nat)
  /-- triangle `(u; e1, e2; r)`: the colour of the crossing of the edges `a < b` -/
  | cx (u e1 e2 r a b : Nat)
  deriving DecidableEq, Hashable, Repr

inductive Node where
  | const (id : Nat) (b : Bool)
  | var (id : Nat) (x : Var)
  | not (id : Nat) (a : Node)
  | and (id : Nat) (as : List Node)
  | xor (id : Nat) (a b : Node)
  deriving Repr, Inhabited

namespace Node

def id : Node → Nat
  | const i _ | var i _ | not i _ | and i _ | xor i _ _ => i

/-! ### Meaning -/

mutual
/-- The truth value of an expression under an assignment of the unknowns. -/
def eval (σ : Var → Bool) : Node → Bool
  | const _ b => b
  | var _ x => σ x
  | not _ a => !(eval σ a)
  | and _ as => evalAll σ as
  | xor _ a b => (eval σ a) != (eval σ b)
def evalAll (σ : Var → Bool) : List Node → Bool
  | [] => true
  | a :: as => eval σ a && evalAll σ as
end

theorem evalAll_eq (σ : Var → Bool) (as : List Node) : evalAll σ as = as.all (eval σ) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [evalAll, ih]

@[simp] theorem eval_const (σ : Var → Bool) (i : Nat) (b : Bool) : eval σ (const i b) = b := by simp [eval]
@[simp] theorem eval_var (σ : Var → Bool) (i : Nat) (x : Var) : eval σ (var i x) = σ x := by simp [eval]
@[simp] theorem eval_not (σ : Var → Bool) (i : Nat) (a : Node) : eval σ (not i a) = !(eval σ a) := by simp [eval]
@[simp] theorem eval_and (σ : Var → Bool) (i : Nat) (as : List Node) : eval σ (and i as) = as.all (eval σ) := by
  simp [eval, evalAll_eq]
@[simp] theorem eval_xor (σ : Var → Bool) (i : Nat) (a b : Node) :
    eval σ (xor i a b) = ((eval σ a) != (eval σ b)) := by simp [eval]

/-! ### Equality of nodes, decided by comparing them completely -/

mutual
def beq : Node → Node → Bool
  | const i b, const j c => i == j && b == c
  | var i x, var j y => i == j && x == y
  | not i a, not j b => i == j && beq a b
  | and i as, and j bs => i == j && beqList as bs
  | xor i a b, xor j c d => i == j && beq a c && beq b d
  | _, _ => false
def beqList : List Node → List Node → Bool
  | [], [] => true
  | a :: as, b :: bs => beq a b && beqList as bs
  | _, _ => false
end

mutual
theorem eq_of_beq : ∀ (a b : Node), beq a b = true → a = b
  | const i b, const j c, h => by simp [beq] at h; simp [h]
  | var i x, var j y, h => by simp [beq] at h; simp [h]
  | not i a, not j b, h => by
      simp [beq] at h; obtain ⟨h1, h2⟩ := h
      have := eq_of_beq a b h2; simp [h1, this]
  | and i as, and j bs, h => by
      simp [beq] at h; obtain ⟨h1, h2⟩ := h
      have := eq_of_beqList as bs h2; simp [h1, this]
  | xor i a b, xor j c d, h => by
      simp [beq] at h; obtain ⟨⟨h1, h2⟩, h3⟩ := h
      have := eq_of_beq a c h2; have := eq_of_beq b d h3; simp [h1, *]
  | const .., var .., h | const .., not .., h | const .., and .., h | const .., xor .., h
  | var .., const .., h | var .., not .., h | var .., and .., h | var .., xor .., h
  | not .., const .., h | not .., var .., h | not .., and .., h | not .., xor .., h
  | and .., const .., h | and .., var .., h | and .., not .., h | and .., xor .., h
  | xor .., const .., h | xor .., var .., h | xor .., not .., h | xor .., and .., h => by simp [beq] at h
theorem eq_of_beqList : ∀ (as bs : List Node), beqList as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
      simp [beqList] at h; obtain ⟨h1, h2⟩ := h
      have := eq_of_beq a b h1; have := eq_of_beqList as bs h2; simp [*]
  | [], _ :: _, h | _ :: _, [], h => by simp [beqList] at h
end

mutual
theorem beq_self : ∀ (a : Node), beq a a = true
  | const .. | var .. => by simp [beq]
  | not _ a => by simp [beq, beq_self a]
  | and _ as => by simp [beq, beqList_self as]
  | xor _ a b => by simp [beq, beq_self a, beq_self b]
theorem beqList_self : ∀ (as : List Node), beqList as as = true
  | [] => rfl
  | a :: as => by simp [beqList, beq_self a, beqList_self as]
end

instance : BEq Node := ⟨beq⟩

instance : LawfulBEq Node where
  eq_of_beq := fun {a b} h => eq_of_beq a b h
  rfl := fun {a} => beq_self a

def isTrue : Node → Bool
  | const _ true => true
  | _ => false

def isFalse : Node → Bool
  | const _ false => true
  | _ => false

theorem eval_of_isTrue {σ : Var → Bool} {a : Node} (h : a.isTrue = true) : eval σ a = true := by
  cases a <;> simp_all [isTrue]
  rename_i b; cases b <;> simp_all [isTrue]

theorem eval_of_isFalse {σ : Var → Bool} {a : Node} (h : a.isFalse = true) : eval σ a = false := by
  cases a <;> simp_all [isFalse]
  rename_i b; cases b <;> simp_all [isFalse]

end Node

/-! ### The table of nodes -/

/-- What the Python program uses as the key of a node: the operation and the numbers of the parts. -/
inductive Key where
  | const (b : Bool)
  | var (x : Var)
  | not (a : Nat)
  | and (as : List Nat)
  | xor (a b : Nat)
  deriving DecidableEq, Hashable

structure Table where
  nodes : Std.HashMap Key Node := {}
  /-- the number of the next new node -/
  next : Nat := 1

abbrev M := StateM Table

/-- The constants; the Python program makes them first, so they have the numbers 1 and 2. -/
def tt : Node := .const 1 true
def ff : Node := .const 2 false

def Table.initial : Table :=
  { nodes := (({} : Std.HashMap Key Node).insert (.const true) tt).insert (.const false) ff, next := 3 }

/-- `_mk` of the Python program: the node with this key, made now unless it is in the table.  A node
taken from the table is used only if it is the node asked for (`shape` with its own number). -/
def mk (k : Key) (shape : Nat → Node) : M Node := fun t =>
  match t.nodes[k]? with
  | some n => if n == shape n.id then (n, t) else
      let n := shape t.next
      (n, { nodes := t.nodes.insert k n, next := t.next + 1 })
  | none =>
      let n := shape t.next
      (n, { nodes := t.nodes.insert k n, next := t.next + 1 })

/-- A statement about the value that a computation returns, whatever the table is. -/
def Ret {α : Type} (m : M α) (Q : α → Prop) : Prop := ∀ t : Table, Q (m t).1

theorem Ret.pure {α : Type} {Q : α → Prop} {a : α} (h : Q a) : Ret (Pure.pure a : M α) Q := fun _ => h

theorem Ret.bind {α β : Type} {Q : α → Prop} {R : β → Prop} {m : M α} {f : α → M β}
    (hm : Ret m Q) (hf : ∀ a, Q a → Ret (f a) R) : Ret (m >>= f) R := fun t => hf _ (hm t) _

theorem Ret.mono {α : Type} {Q R : α → Prop} {m : M α} (hm : Ret m Q) (h : ∀ a, Q a → R a) : Ret m R :=
  fun t => h _ (hm t)

theorem Ret.and {α : Type} {Q R : α → Prop} {m : M α} (h1 : Ret m Q) (h2 : Ret m R) :
    Ret m (fun a => Q a ∧ R a) := fun t => ⟨h1 t, h2 t⟩

theorem Ret.map {α β : Type} {Q : β → Prop} {m : M α} {f : α → β} (hm : Ret m (fun a => Q (f a))) :
    Ret (f <$> m) Q := fun t => hm t

/-- The lists have the same length, and corresponding elements are related. -/
inductive All2 {α β : Type} (Q : α → β → Prop) : List α → List β → Prop
  | nil : All2 Q [] []
  | cons {a b as bs} : Q a b → All2 Q as bs → All2 Q (a :: as) (b :: bs)

theorem Ret.mapM {α β : Type} {Q : α → β → Prop} {f : α → M β} :
    ∀ {l : List α}, (∀ a ∈ l, Ret (f a) (Q a)) → Ret (l.mapM f) (fun bs => All2 Q l bs)
  | [], _ => by
      rw [List.mapM_nil]; exact Ret.pure All2.nil
  | a :: l, h => by
      rw [List.mapM_cons]
      refine Ret.bind (h a (by simp)) (fun b hb => ?_)
      refine Ret.bind (Ret.mapM (fun a' ha' => h a' (by simp [ha']))) (fun bs hbs => ?_)
      exact Ret.pure (All2.cons hb hbs)

theorem mk_ret (k : Key) (shape : Nat → Node) : Ret (mk k shape) (fun n => ∃ i, n = shape i) := by
  intro t
  unfold mk
  split
  · rename_i n _
    split
    · rename_i h; exact ⟨n.id, eq_of_beq h⟩
    · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-! ### The operations -/

def mkVar (x : Var) : M Node := mk (.var x) (fun i => .var i x)

theorem mkVar_ret (σ : Var → Bool) (x : Var) : Ret (mkVar x) (fun n => n.eval σ = σ x) :=
  (mk_ret _ _).mono (fun n ⟨i, h⟩ => by simp [h])

def mkNot (a : Node) : M Node :=
  match a with
  | .const _ true => pure ff
  | .const _ false => pure tt
  | .not _ b => pure b
  | a => mk (.not a.id) (fun i => .not i a)

theorem mkNot_ret (σ : Var → Bool) (a : Node) : Ret (mkNot a) (fun n => n.eval σ = !(a.eval σ)) := by
  unfold mkNot
  split
  · exact Ret.pure (by simp [ff])
  · exact Ret.pure (by simp [tt])
  · exact Ret.pure (by simp)
  · exact (mk_ret _ _).mono (fun n ⟨i, h⟩ => by simp [h])

/-- `And` of the Python program. -/
def mkAnd (xs : List Node) : M Node :=
  if xs.any Node.isFalse then pure ff else
  let out := ((xs.filter (fun x => !x.isTrue)).eraseDups).mergeSort (fun a b => a.id ≤ b.id)
  if out.any (fun n => match n with | .not _ a => out.contains a | _ => false) then pure ff else
  match out with
  | [] => pure tt
  | [a] => pure a
  | out => mk (.and (out.map Node.id)) (fun i => .and i out)

theorem all_eval_filter (σ : Var → Bool) (xs : List Node) :
    (xs.filter (fun x => !x.isTrue)).all (Node.eval σ) = xs.all (Node.eval σ) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x.isTrue = true
    · simp [List.filter, h, ih, Node.eval_of_isTrue h]
    · simp [List.filter, h, ih]

theorem all_eraseDups {α : Type} [BEq α] [LawfulBEq α] (p : α → Bool) (l : List α) :
    l.eraseDups.all p = l.all p := by
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true]
  constructor
  · intro h a ha; exact h a (List.mem_eraseDups.mpr ha)
  · intro h a ha; exact h a (List.mem_eraseDups.mp ha)

theorem mkAnd_ret (σ : Var → Bool) (xs : List Node) :
    Ret (mkAnd xs) (fun n => n.eval σ = xs.all (Node.eval σ)) := by
  unfold mkAnd
  split
  · rename_i h
    refine Ret.pure ?_
    obtain ⟨x, hx, hf⟩ := List.any_eq_true.mp h
    have : xs.all (Node.eval σ) = false := by
      rw [List.all_eq_false]; exact ⟨x, hx, by simp [Node.eval_of_isFalse hf]⟩
    simp [ff, this]
  · have key : (((xs.filter (fun x => !x.isTrue)).eraseDups).mergeSort (fun a b => a.id ≤ b.id)).all (Node.eval σ)
        = xs.all (Node.eval σ) := by
      rw [(List.mergeSort_perm _ _).all_eq, all_eraseDups, all_eval_filter]
    generalize (((xs.filter (fun x => !x.isTrue)).eraseDups).mergeSort (fun a b => a.id ≤ b.id)) = out at key
    simp only
    split
    · rename_i h
      refine Ret.pure ?_
      obtain ⟨n, hn, hc⟩ := List.any_eq_true.mp h
      have : out.all (Node.eval σ) = false := by
        cases n with
        | not i a =>
          simp only [List.contains_iff_mem] at hc
          rw [List.all_eq_false]
          by_cases ha : a.eval σ = true
          · exact ⟨_, hn, by simp [ha]⟩
          · exact ⟨_, hc, ha⟩
        | _ => simp at hc
      simp [ff, ← key, this]
    · split
      · exact Ret.pure (by simp [tt, ← key])
      · exact Ret.pure (by simp [← key])
      · exact (mk_ret _ _).mono (fun n ⟨i, h⟩ => by simp [h, key])

/-- `Or` of the Python program: not (and of the negations). -/
def mkOr (xs : List Node) : M Node := do
  let ns ← xs.mapM mkNot
  let a ← mkAnd ns
  mkNot a

theorem mkOr_ret (σ : Var → Bool) (xs : List Node) :
    Ret (mkOr xs) (fun n => n.eval σ = xs.any (Node.eval σ)) := by
  unfold mkOr
  refine Ret.bind (Ret.mapM (Q := fun x n => n.eval σ = !(x.eval σ)) (fun a _ => mkNot_ret σ a)) (fun ns hns => ?_)
  refine Ret.bind (mkAnd_ret σ ns) (fun a ha => ?_)
  refine (mkNot_ret σ a).mono (fun n hn => ?_)
  rw [hn, ha]
  clear hn ha
  induction hns with
  | nil => rfl
  | cons h _ ih => simp [h, ← ih, Bool.not_and]

def stripNot : Node → Node × Bool
  | .not _ a => (a, true)
  | a => (a, false)

theorem eval_stripNot (σ : Var → Bool) (a : Node) : a.eval σ = ((stripNot a).1.eval σ != (stripNot a).2) := by
  unfold stripNot; split <;> simp

/-- `Xor` of the Python program. -/
def mkXor (a b : Node) : M Node :=
  if a.isFalse then pure b
  else if b.isFalse then pure a
  else if a.isTrue then mkNot b
  else if b.isTrue then mkNot a
  else if a == b then pure ff
  else
    let a' := stripNot a
    let b' := stripNot b
    if a'.1 == b'.1 then pure (if a'.2 != b'.2 then tt else ff)
    else
      let p := if a'.1.id > b'.1.id then b'.1 else a'.1
      let q := if a'.1.id > b'.1.id then a'.1 else b'.1
      mk (.xor p.id q.id) (fun i => .xor i p q) >>= fun n => if a'.2 != b'.2 then mkNot n else pure n

theorem mkXor_ret (σ : Var → Bool) (a b : Node) :
    Ret (mkXor a b) (fun n => n.eval σ = (a.eval σ != b.eval σ)) := by
  unfold mkXor
  split
  · rename_i h; exact Ret.pure (by simp [Node.eval_of_isFalse h])
  split
  · rename_i h; exact Ret.pure (by simp [Node.eval_of_isFalse h])
  split
  · rename_i h; exact (mkNot_ret σ b).mono (fun n hn => by simp [hn, Node.eval_of_isTrue h])
  split
  · rename_i h; exact (mkNot_ret σ a).mono (fun n hn => by simp [hn, Node.eval_of_isTrue h])
  split
  · rename_i h; have := eq_of_beq h; subst this; exact Ret.pure (by simp [ff])
  simp only
  have ea := eval_stripNot σ a
  have eb := eval_stripNot σ b
  generalize stripNot a = sa at ea
  generalize stripNot b = sb at eb
  obtain ⟨a1, na⟩ := sa
  obtain ⟨b1, nb⟩ := sb
  simp only at ea eb ⊢
  split
  · rename_i h
    have h' := eq_of_beq h
    refine Ret.pure ?_
    rw [ea, eb, h']
    cases na <;> cases nb <;> simp [tt, ff]
  · refine Ret.bind (mk_ret _ _) (fun n ⟨i, hn⟩ => ?_)
    have hx : n.eval σ = (a1.eval σ != b1.eval σ) := by
      rw [hn]; split <;> simp [Bool.xor_comm]
    split
    · rename_i hneg
      refine (mkNot_ret σ n).mono (fun n' hn' => ?_)
      rw [hn', hx, ea, eb]
      cases na <;> cases nb <;> simp at hneg ⊢
    · rename_i hneg
      refine Ret.pure ?_
      rw [hx, ea, eb]
      cases na <;> cases nb <;> simp at hneg ⊢

/-- `a == b` of the Python program, for expressions: `Xor(a, Not(b))`. -/
def mkEq (a b : Node) : M Node := do
  let nb ← mkNot b
  mkXor a nb

theorem mkEq_ret (σ : Var → Bool) (a b : Node) :
    Ret (mkEq a b) (fun n => n.eval σ = (a.eval σ == b.eval σ)) := by
  unfold mkEq
  refine Ret.bind (mkNot_ret σ b) (fun nb hnb => ?_)
  refine (mkXor_ret σ a nb).mono (fun n hn => ?_)
  rw [hn, hnb]; cases a.eval σ <;> cases b.eval σ <;> rfl

/-- `If(c, a, b)` of the Python program, for expressions. -/
def mkIte (c a b : Node) : M Node :=
  if c.isTrue then pure a
  else if c.isFalse then pure b
  else if a == b then pure a
  else do
    let x ← mkAnd [c, a]
    let nc ← mkNot c
    let y ← mkAnd [nc, b]
    mkOr [x, y]

theorem mkIte_ret (σ : Var → Bool) (c a b : Node) :
    Ret (mkIte c a b) (fun n => n.eval σ = (if c.eval σ then a.eval σ else b.eval σ)) := by
  unfold mkIte
  split
  · rename_i h; exact Ret.pure (by simp [Node.eval_of_isTrue h])
  split
  · rename_i h; exact Ret.pure (by simp [Node.eval_of_isFalse h])
  split
  · rename_i h; have := eq_of_beq h; subst this; exact Ret.pure (by simp)
  refine Ret.bind (mkAnd_ret σ [c, a]) (fun x hx => ?_)
  refine Ret.bind (mkNot_ret σ c) (fun nc hnc => ?_)
  refine Ret.bind (mkAnd_ret σ [nc, b]) (fun y hy => ?_)
  refine (mkOr_ret σ [x, y]).mono (fun n hn => ?_)
  rw [hn]; simp [hx, hy, hnc]
  cases c.eval σ <;> simp

end Thrackle
