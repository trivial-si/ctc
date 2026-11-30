/-
Abstract patterns and the conditions (K) and (T) of the paper, stated directly.

Nothing in this file refers to expressions or formulas.  A graph with a rotation system is an
`Inst`; its edges are the numbers below `G.m`, an edge `e` runs from `G.tail e` to `G.head e`, and
`G.rotAt u` is the counterclockwise list of the edges at `u`.
-/
import ThrackleFormula.Conditions

namespace Thrackle

/-- An abstract pattern on `G` (Definition 2.1): a sign for any two independent edges, and a linear
order `<_e` on `I(e)` for every edge `e`.  The rotation system is part of `G`. -/
structure Pattern (G : Inst) where
  /-- `sgn e f`: `+1` or `-1` -/
  sgn : Nat → Nat → Int
  /-- `lt e f g`: `f <_e g` -/
  lt : Nat → Nat → Nat → Bool
  sgn_val : ∀ e f, G.indep e f = true → sgn e f = 1 ∨ sgn e f = -1
  sgn_anti : ∀ e f, G.indep e f = true → sgn f e = - sgn e f
  lt_trans : ∀ e f g h, G.indep e f = true → G.indep e g = true → G.indep e h = true →
    lt e f g = true → lt e g h = true → lt e f h = true
  lt_total : ∀ e f g, G.indep e f = true → G.indep e g = true → f ≠ g → lt e f g = true ∨ lt e g f = true
  lt_asymm : ∀ e f g, G.indep e f = true → G.indep e g = true → lt e f g = true → lt e g f = false

namespace Pattern

variable {G : Inst} (P : Pattern G)

theorem lt_irrefl (e f : Nat) (h : G.indep e f = true) : P.lt e f f = false := by
  cases hl : P.lt e f f with
  | false => rfl
  | true => have := P.lt_asymm e f f h h hl; rw [hl] at this; exact this

/-- for different edges of `I(e)`: not `f <_e g` is `g <_e f` -/
theorem not_lt (e f g : Nat) (hf : G.indep e f = true) (hg : G.indep e g = true) (hne : f ≠ g) :
    (!P.lt e f g) = P.lt e g f := by
  cases h1 : P.lt e f g with
  | true => simp [P.lt_asymm e f g hf hg h1]
  | false =>
    rcases P.lt_total e f g hf hg hne with h | h
    · rw [h1] at h; simp at h
    · simp [h]

end Pattern

/-! ### Condition (K) -/

/-- The four items of the list of Definition 2.4, for a cut edge `r` from `x` to `y`: the left side
of `r`, the corner `y`, the right side of `r`, the corner `x`. -/
inductive Place where
  | left | cornerY | right | cornerX
  deriving DecidableEq

/-- the number of the item in the list -/
def Place.item : Place → Nat
  | .left => 0 | .cornerY => 1 | .right => 2 | .cornerX => 3

variable {G : Inst}

/-- Where the leg of `e` attached to `z` ends (Definition 2.4).  An edge with an end on `r` has one
leg, which ends at that corner.  Otherwise the leg attached to the tail of `e` ends on the left side
of `r` if `sgn(e, r) = +1` and on the right side if `sgn(e, r) = -1`, and the leg attached to the
head the other way round. -/
def place (P : Pattern G) (r e z : Nat) : Place :=
  if G.touches r e then (if G.commonEnd r e = G.tail r then .cornerX else .cornerY)
  else if (z = G.tail e) = (P.sgn e r = 1) then .left else .right

/-- The end of the leg of `e` attached to `z` comes before the end of the leg of `f` attached to `w`
in the list of Definition 2.4: first by item; on the left side in the order `<_r`; on the right side
in the opposite order; at a corner clockwise, starting after `r`, that is, `f` before `e` in the
counterclockwise list that starts after `r`. -/
def precedes (P : Pattern G) (r e z f w : Nat) : Bool :=
  if (place P r e z).item < (place P r f w).item then true
  else if (place P r f w).item < (place P r e z).item then false
  else match place P r e z with
    | .left => P.lt r e f
    | .right => P.lt r f e
    | .cornerY => decide ((G.ccwFrom (G.head r) r).idxOf f < (G.ccwFrom (G.head r) r).idxOf e)
    | .cornerX => decide ((G.ccwFrom (G.tail r) r).idxOf f < (G.ccwFrom (G.tail r) r).idxOf e)

/-- `X ∈ (A, B)`: the leg end `X` comes strictly between `A` and `B` on the way from `A` to `B` in
the cyclic order.  (A leg end is given by its edge and the vertex to which the leg is attached.) -/
def inside (P : Pattern G) (r : Nat) (a b x : Nat × Nat) : Bool :=
  if precedes P r a.1 a.2 b.1 b.2 then precedes P r a.1 a.2 x.1 x.2 && precedes P r x.1 x.2 b.1 b.2
  else precedes P r a.1 a.2 x.1 x.2 || precedes P r x.1 x.2 b.1 b.2

/-- (K1) for the cut edge `r`: if `a, b, c` are edges at `z` that occur in this order in the rotation
at `z`, read cyclically from any starting point, then `E(b, z) ∈ (E(a, z), E(c, z))`. -/
def K1 (P : Pattern G) (r : Nat) : Prop :=
  ∀ z a b c k : Nat, z ≠ G.tail r → z ≠ G.head r →
    inOrder ((G.rotAt z).drop k ++ (G.rotAt z).take k) a b c = true →
    inside P r (a, z) (c, z) (b, z) = true

/-- `f` meets the leg of `e` attached to `z`: `e` has an end on `r`, or `z = t(e)` and `f <_e r`, or
`z = h(e)` and `r <_e f`. -/
def meetsLeg (P : Pattern G) (r e z f : Nat) : Bool :=
  G.touches r e || (if z = G.tail e then P.lt e f r else P.lt e r f)

/-- One term of the sum of (K2). -/
def k2term (P : Pattern G) (r z w : Nat) (e : Nat) (εe : Int) (f : Nat) (εf : Int) : Int :=
  if G.indep e f && meetsLeg P r e z f && meetsLeg P r f w e then εe * εf * P.sgn e f else 0

/-- `ε_z(e1)`: `+1` if `e1` is directed towards `z`, that is, `z` is not its tail. -/
def epsIn (G : Inst) (e z : Nat) : Int := if z = G.tail e then -1 else 1
/-- `ε_z(e2)`: `+1` if `e2` is directed away from `z`, that is, `z` is its tail. -/
def epsOut (G : Inst) (e z : Nat) : Int := if z = G.tail e then 1 else -1

/-- (K2) for the cut edge `r`. -/
def K2 (P : Pattern G) (r : Nat) : Prop :=
  ∀ z w e1 e2 f1 f2 : Nat, e1 < G.m → e2 < G.m → f1 < G.m → f2 < G.m →
    z ≠ w → z ≠ G.tail r → z ≠ G.head r → w ≠ G.tail r → w ≠ G.head r →
    e1 ≠ e2 → f1 ≠ f2 → G.isAt e1 z = true → G.isAt e2 z = true → G.isAt f1 w = true → G.isAt f2 w = true →
    k2term P r z w e1 (epsIn G e1 z) f1 (epsIn G f1 w) + k2term P r z w e1 (epsIn G e1 z) f2 (epsOut G f2 w)
      + k2term P r z w e2 (epsOut G e2 z) f1 (epsIn G f1 w) + k2term P r z w e2 (epsOut G e2 z) f2 (epsOut G f2 w)
    = (if inside P r (e1, z) (e2, z) (f1, w) then 1 else 0) - (if inside P r (e1, z) (e2, z) (f2, w) then 1 else 0)

/-! ### Condition (T) -/

/-- A coloured point of an edge `e`: its tail, its head, or its crossing with the edge `f`. -/
inductive Pt where
  | tail | head | cross (f : Nat)

/-- The colours of a triangle: of the vertices, and of the crossings of two edges (`x a b` for `a < b`). -/
structure Colouring where
  v : Nat → Bool
  x : Nat → Nat → Bool

def Colouring.at (c : Colouring) (G : Inst) (e : Nat) : Pt → Bool
  | .tail => c.v (G.tail e)
  | .head => c.v (G.head e)
  | .cross f => c.x (min e f) (max e f)

/-- `p` is a coloured point of `e` for the triangle `(u; e1, e2; r)`: an end of `e` other than `u`,
or the crossing with an edge of `I(e)` other than `e1, e2, r`. -/
def isPt (G : Inst) (u e1 e2 r e : Nat) : Pt → Bool
  | .tail => G.tail e != u
  | .head => G.head e != u
  | .cross f => decide (f < G.m) && G.indep e f && f != e1 && f != e2 && f != r

/-- `p <_e q` for coloured points: the tail comes first and the head last. -/
def ptLt (P : Pattern G) (e : Nat) : Pt → Pt → Bool
  | .tail, .head => true
  | .tail, .cross _ => true
  | .cross _, .head => true
  | .cross f, .cross g => P.lt e f g
  | _, _ => false

/-- `p <_e s <_e q` for a coloured point `p`, an edge `s` of `I(e)` and a coloured point `q` -/
def sideBetween (P : Pattern G) (e : Nat) (p : Pt) (s : Nat) (q : Pt) : Bool :=
  (match p with | .tail => true | .head => false | .cross f => P.lt e f s) &&
  (match q with | .tail => false | .head => true | .cross g => P.lt e s g)

/-- `e` meets the edge `s` of the triangle `(u; e1, e2; r)` on the triangle (Definition 2.2): for
`s = r`, `e` lies between `e1` and `e2` in `<_r`; for `s = e_i`, `e` lies between `u` and `r` in
`<_s`. -/
def meetsSide (P : Pattern G) (u e1 e2 r e s : Nat) : Bool :=
  if s = r then (P.lt r e1 e && P.lt r e e2) || (P.lt r e2 e && P.lt r e e1)
  else if G.tail s = u then P.lt s e r else P.lt s r e

/-- `s` is counted on the right-hand side of the equation of (T) for the points `p <_e q`. -/
def sideCounts (P : Pattern G) (u e1 e2 r e : Nat) (p q : Pt) (s : Nat) : Bool :=
  G.indep e s && meetsSide P u e1 e2 r e s && sideBetween P e p s q

/-- Condition (T) for the triangle `(u; e1, e2; r)`: there are colours such that for every edge `e`
other than `e1, e2, r` and coloured points `p <_e q` of `e`, the colours of `p` and `q` differ
exactly if the number of sides `s` with `p <_e s <_e q` that `e` meets is odd. -/
def T (P : Pattern G) (u e1 e2 r : Nat) : Prop :=
  ∃ c : Colouring, ∀ (e : Nat) (p q : Pt), e < G.m → e ≠ e1 → e ≠ e2 → e ≠ r →
    isPt G u e1 e2 r e p = true → isPt G u e1 e2 r e q = true → ptLt P e p q = true →
    (c.at G e p != c.at G e q) =
      (sideCounts P u e1 e2 r e p q e1 != (sideCounts P u e1 e2 r e p q e2 != sideCounts P u e1 e2 r e p q r))

/-- A triangle (Definition 2.2): a vertex `u`, two different edges at `u`, and an edge independent of both. -/
def IsTriangle (G : Inst) (u e1 e2 r : Nat) : Prop :=
  e1 < G.m ∧ e2 < G.m ∧ r < G.m ∧
  e1 ≠ e2 ∧ G.isAt e1 u = true ∧ G.isAt e2 u = true ∧ G.indep r e1 = true ∧ G.indep r e2 = true

/-- The pattern satisfies (T) and (K). -/
structure Satisfies (P : Pattern G) : Prop where
  k1 : ∀ r, r < G.m → K1 P r
  k2 : ∀ r, r < G.m → K2 P r
  t : ∀ u e1 e2 r, IsTriangle G u e1 e2 r → T P u e1 e2 r

end Thrackle
