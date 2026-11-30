/-
speccheck FILE
speccheck instances

A test of the STATEMENT of `ThrackleFormula/Spec.lean` on data.  The file FILE (written by
`tests/spec_check.py`) contains graphs with rotation systems, abstract patterns on them, and for
triangles of the graph a colouring.  For each pattern the program builds a `Pattern G` of
`Spec.lean` and evaluates every instance of (K1), (K2) and (T) with the definitions of `Spec.lean`
themselves (`inside`, `k2term`, `epsIn`, `epsOut`, `inOrder`, `isPt`, `ptLt`, `sideCounts`,
`Colouring.at`): this file contains no second version of any of them.  For the crossing pattern of
a thrackle every instance must hold; if one did not, `Satisfies` would say more than the paper.

`speccheck instances` tests that the 488 cases of `Graphs.lean` (`Thrackle.instances`, N = 5..16) are graphs
with rotation systems (`graphProblems`), which the statements of `Spec.lean` take for granted.

What is proved here and what is only computed:

* `Data.toPattern` builds a `Pattern G` from the signs and the lists of the file; its five laws are
  proved (no `sorry`, no axiom of its own).
* `K1_iff`, `K2_iff`, `T_of_colouring` and `satisfies_of_instances` say that the statements of
  `Spec.lean` are exactly "every instance holds", where an instance is given by `K1Hyp`/`K1Concl`,
  `K2Hyp`/`K2Lhs`/`K2Rhs`, `THyp`/`TLhs`/`TRhs` below.  So these are not transcriptions that
  could contain a slip of the pen: Lean has checked that they are the bodies of `K1`, `K2`, `T`.
* The quantifiers of `Spec.lean` range over all natural numbers.  The program runs through finite
  ranges only.  For the functions that count the instances (`k1Tuples`, `checkK1`, `checkK2`,
  `checkTriangle`, `checkAll`) the comments say why no instance lies outside of the ranges; that is
  an argument in words, which uses the properties of the data that `problems` tests when the
  program runs.
* For the functions `allK1`, `allK2`, `allT`, `allTriangles`, `allOk`, which only answer yes or
  no, it is proved: `satisfies_of_allOk` says that `allOk G d cols = true` implies
  `Satisfies (d.toPattern G)`.  The program evaluates `allOk` as compiled code; so "PROVED 1" in
  its output means `Satisfies` for that pattern, if one trusts the Lean compiler.
* For three small patterns `allOk` is evaluated by Lean's kernel, so that `Satisfies` is a theorem
  for them (`pentagon_satisfies`, `pentagonTail_satisfies`, `heptagon_satisfies`).  These three
  proofs take most of the 40 seconds that this file needs to compile.

Format of FILE: one record per line, the numbers separated by blanks.

    pattern NAME                      starts a pattern
    n N                               the number of vertices
    edges T0 H0 T1 H1 ...             tail and head of the edges 0, 1, ...
    rot V E E ...                     the counterclockwise list of the edges at the vertex V
    signs E F S E F S ...             for independent E < F: S = 1 if sgn(E, F) = +1, S = 0 if -1
    order E F F ...                   the edges that cross E, in the order in which E meets them
    tri U E1 E2 R K V.. A B A B ...   a colouring for the triangle (U; E1, E2; R), E1 < E2: the K
                                      vertices V.. and the crossings of A and B (A < B) have the
                                      colour "true", all other points the colour "false"
    end                               the pattern is complete: check it and print the result

Output: for every pattern one line

    RESULT NAME | K1 i h f | K2 i h f | Kr f0 f1 ... | TRI t c g | T i h f o | PROVED s b0 b1 ...

(i instances, h of them hold, f fail; `Kr`: the number of failing instances of (K1) and (K2) for
each cut edge r; t triangles, c of them with a colouring in the file, g of these with every
instance true; o instances of (T) in which the colours must differ; `PROVED`: the answers of the
functions for which the ranges are proved to suffice, s = 1 if `allOk` is true, which implies
`Satisfies`, and b_r = 1 if `allK1` and `allK2` are true for the cut edge r), preceded by a line
`FAIL NAME | ...` for the first failing instances of each kind, with the values of both sides.
The exit code is 0 if the file was read without an error.
-/
import ThrackleFormula.Spec

namespace Thrackle
namespace SpecCheck

/-! ### The pattern of the data -/

/-- An abstract pattern as it stands in the file. -/
structure Data where
  /-- for `e < f`: `sgn(e, f) = +1` (the edge `e` crosses `f` from the left of `f` to its right) -/
  sign : Nat → Nat → Bool
  /-- the edges that cross `e`, in the order in which `e`, run through from its tail to its head, meets them -/
  order : Nat → List Nat

namespace Data

variable (d : Data)

/-- The place of `f` on `e`: its index in the list of `e`.  A number that does not occur in the list
gets a place of its own behind the list, so that `<_e` is a linear order of all numbers and the laws
of `Pattern` hold without any assumption on the data. -/
def pos (e f : Nat) : Nat :=
  if (d.order e).idxOf f < (d.order e).length then (d.order e).idxOf f else (d.order e).length + 1 + f

/-- Different numbers have different places. -/
theorem pos_inj (e f g : Nat) (h : d.pos e f = d.pos e g) : f = g := by
  unfold pos at h
  by_cases hf : (d.order e).idxOf f < (d.order e).length <;>
    by_cases hg : (d.order e).idxOf g < (d.order e).length
  · -- both occur in the list: the entry at the index of `f` is `f`, and the same for `g`
    rw [if_pos hf, if_pos hg] at h
    have h1 : (d.order e)[(d.order e).idxOf f]? = some f := by
      rw [List.getElem?_eq_getElem hf, List.getElem_idxOf hf]
    have h2 : (d.order e)[(d.order e).idxOf g]? = some g := by
      rw [List.getElem?_eq_getElem hg, List.getElem_idxOf hg]
    rw [h, h2] at h1
    exact (Option.some.inj h1).symm
  · rw [if_pos hf, if_neg hg] at h; omega
  · rw [if_neg hf, if_pos hg] at h; omega
  · rw [if_neg hf, if_neg hg] at h; omega

/-- The pattern of the data: `sgn(e, f)` is read from the table for `e < f` and is `-sgn(f, e)`
otherwise; `f <_e g` if `f` stands before `g` in the list of `e`. -/
def toPattern (G : Inst) : Pattern G where
  sgn e f := if e < f then (if d.sign e f then 1 else -1) else (if d.sign f e then -1 else 1)
  lt e f g := decide (d.pos e f < d.pos e g)
  sgn_val := by
    intro e f _
    by_cases h1 : e < f
    · by_cases h2 : d.sign e f = true <;> simp [h1, h2]
    · by_cases h2 : d.sign f e = true <;> simp [h1, h2]
  sgn_anti := by
    intro e f h
    have hne : e ≠ f := by
      intro heq
      subst heq
      simp [Inst.indep] at h
    by_cases h1 : e < f
    · have h2 : ¬ f < e := by omega
      by_cases h3 : d.sign e f = true <;> simp [h1, h2, h3]
    · have h2 : f < e := by omega
      by_cases h3 : d.sign f e = true <;> simp [h1, h2, h3]
  lt_trans := by
    intro e f g h _ _ _ h1 h2
    simp only [decide_eq_true_eq] at h1 h2 ⊢
    omega
  lt_total := by
    intro e f g _ _ hne
    have h : d.pos e f ≠ d.pos e g := fun h => hne (d.pos_inj e f g h)
    simp only [decide_eq_true_eq]
    omega
  lt_asymm := by
    intro e f g _ _ h
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢
    omega

end Data

/-! ### The instances of the conditions

Each condition of `Spec.lean` has the form "for all ..., if (hypotheses) then (conclusion)".  The
hypotheses and the two sides of the conclusion get names here, so that the program can evaluate them
one by one; the theorems say that nothing was changed by that. -/

variable {G : Inst}

/-- The hypotheses of the instance `(z, a, b, c, k)` of (K1) for the cut edge `r`. -/
def K1Hyp (G : Inst) (r z a b c k : Nat) : Prop :=
  z ≠ G.tail r ∧ z ≠ G.head r ∧ inOrder ((G.rotAt z).drop k ++ (G.rotAt z).take k) a b c = true

/-- The conclusion of that instance. -/
def K1Concl (P : Pattern G) (r z a b c : Nat) : Prop :=
  inside P r (a, z) (c, z) (b, z) = true

theorem K1_iff (P : Pattern G) (r : Nat) :
    K1 P r ↔ ∀ z a b c k, K1Hyp G r z a b c k → K1Concl P r z a b c :=
  ⟨fun h z a b c k ⟨h1, h2, h3⟩ => h z a b c k h1 h2 h3,
   fun h z a b c k h1 h2 h3 => h z a b c k ⟨h1, h2, h3⟩⟩

/-- The hypotheses of the instance `(z, w, e1, e2, f1, f2)` of (K2) for the cut edge `r`. -/
def K2Hyp (G : Inst) (r z w e1 e2 f1 f2 : Nat) : Prop :=
  e1 < G.m ∧ e2 < G.m ∧ f1 < G.m ∧ f2 < G.m ∧
  z ≠ w ∧ z ≠ G.tail r ∧ z ≠ G.head r ∧ w ≠ G.tail r ∧ w ≠ G.head r ∧
  e1 ≠ e2 ∧ f1 ≠ f2 ∧ G.isAt e1 z = true ∧ G.isAt e2 z = true ∧ G.isAt f1 w = true ∧ G.isAt f2 w = true

/-- The left-hand side of (K2): the sum of the four terms. -/
def K2Lhs (P : Pattern G) (r z w e1 e2 f1 f2 : Nat) : Int :=
  k2term P r z w e1 (epsIn G e1 z) f1 (epsIn G f1 w) + k2term P r z w e1 (epsIn G e1 z) f2 (epsOut G f2 w)
    + k2term P r z w e2 (epsOut G e2 z) f1 (epsIn G f1 w) + k2term P r z w e2 (epsOut G e2 z) f2 (epsOut G f2 w)

/-- The right-hand side of (K2). -/
def K2Rhs (P : Pattern G) (r z w e1 e2 f1 f2 : Nat) : Int :=
  (if inside P r (e1, z) (e2, z) (f1, w) then 1 else 0) - (if inside P r (e1, z) (e2, z) (f2, w) then 1 else 0)

theorem K2_iff (P : Pattern G) (r : Nat) :
    K2 P r ↔ ∀ z w e1 e2 f1 f2, K2Hyp G r z w e1 e2 f1 f2 →
      K2Lhs P r z w e1 e2 f1 f2 = K2Rhs P r z w e1 e2 f1 f2 :=
  ⟨fun h z w e1 e2 f1 f2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ =>
      h z w e1 e2 f1 f2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15,
   fun h z w e1 e2 f1 f2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 =>
      h z w e1 e2 f1 f2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩⟩

/-- The hypotheses of the instance `(e, p, q)` of (T) for the triangle `(u; e1, e2; r)`. -/
def THyp (P : Pattern G) (u e1 e2 r e : Nat) (p q : Pt) : Prop :=
  e < G.m ∧ e ≠ e1 ∧ e ≠ e2 ∧ e ≠ r ∧
  isPt G u e1 e2 r e p = true ∧ isPt G u e1 e2 r e q = true ∧ ptLt P e p q = true

/-- The left-hand side of (T): the colours of `p` and `q` differ. -/
def TLhs (G : Inst) (c : Colouring) (e : Nat) (p q : Pt) : Bool :=
  c.at G e p != c.at G e q

/-- The right-hand side of (T): the number of sides that `e` meets between `p` and `q` is odd. -/
def TRhs (P : Pattern G) (u e1 e2 r e : Nat) (p q : Pt) : Bool :=
  sideCounts P u e1 e2 r e p q e1 != (sideCounts P u e1 e2 r e p q e2 != sideCounts P u e1 e2 r e p q r)

/-- If every instance holds for the colouring `c`, then (T) holds for the triangle.  (The converse
is false: (T) only asks for some colouring.) -/
theorem T_of_colouring (P : Pattern G) (c : Colouring) (u e1 e2 r : Nat)
    (h : ∀ e p q, THyp P u e1 e2 r e p q → TLhs G c e p q = TRhs P u e1 e2 r e p q) : T P u e1 e2 r :=
  ⟨c, fun e p q h1 h2 h3 h4 h5 h6 h7 => h e p q ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- A pattern satisfies (T) and (K) in the sense of `Spec.lean` if every instance of (K1) and (K2)
holds and every triangle has a colouring for which every instance of (T) holds. -/
theorem satisfies_of_instances (P : Pattern G) (col : Nat → Nat → Nat → Nat → Colouring)
    (h1 : ∀ r, r < G.m → ∀ z a b c k, K1Hyp G r z a b c k → K1Concl P r z a b c)
    (h2 : ∀ r, r < G.m → ∀ z w e1 e2 f1 f2, K2Hyp G r z w e1 e2 f1 f2 →
      K2Lhs P r z w e1 e2 f1 f2 = K2Rhs P r z w e1 e2 f1 f2)
    (h3 : ∀ u e1 e2 r, IsTriangle G u e1 e2 r → ∀ e p q, THyp P u e1 e2 r e p q →
      TLhs G (col u e1 e2 r) e p q = TRhs P u e1 e2 r e p q) : Satisfies P where
  k1 := fun r hr => (K1_iff P r).mpr (h1 r hr)
  k2 := fun r hr => (K2_iff P r).mpr (h2 r hr)
  t := fun u e1 e2 r ht => T_of_colouring P (col u e1 e2 r) u e1 e2 r (h3 u e1 e2 r ht)

instance (G : Inst) (r z a b c k : Nat) : Decidable (K1Hyp G r z a b c k) := by
  unfold K1Hyp; infer_instance
instance (P : Pattern G) (r z a b c : Nat) : Decidable (K1Concl P r z a b c) := by
  unfold K1Concl; infer_instance
instance (G : Inst) (r z w e1 e2 f1 f2 : Nat) : Decidable (K2Hyp G r z w e1 e2 f1 f2) := by
  unfold K2Hyp; infer_instance
instance (P : Pattern G) (u e1 e2 r e : Nat) (p q : Pt) : Decidable (THyp P u e1 e2 r e p q) := by
  unfold THyp; infer_instance
instance (G : Inst) (u e1 e2 r : Nat) : Decidable (IsTriangle G u e1 e2 r) := by
  unfold IsTriangle; infer_instance

/-! ### Counting -/

/-- The number of failing instances that are printed for each kind. -/
def shown : Nat := 3

/-- Instances that hold, instances that fail, and the first failing ones. -/
structure Tally where
  holds : Nat := 0
  fails : Nat := 0
  first : Array String := #[]

def Tally.add (t : Tally) (ok : Bool) (what : Unit → String) : Tally :=
  if ok then { t with holds := t.holds + 1 }
  else { t with fails := t.fails + 1, first := if t.first.size < shown then t.first.push (what ()) else t.first }

def Tally.total (t : Tally) : Nat := t.holds + t.fails

def Tally.text (t : Tally) : String := s!"{t.total} {t.holds} {t.fails}"

/-! ### (K1) -/

/-- All `(z, a, b, c, k)` for which the third hypothesis of (K1) holds: `a, b, c` occur in this order
in the rotation at `z` read from its `k`-th place.  This hypothesis does not mention the cut edge
or the pattern, so the list is made once for the graph.

Why these ranges suffice (with the properties of the data tested by `problems`):
* `z < G.n`: for `z ≥ G.n` the list `G.rotAt z` is empty, because the file gives no rotation at such
  a number and no edge has it as an end; and `inOrder` is false on the empty list, since it asks
  for an index below the length.
* `a, b, c < G.m`: `inOrder l a b c` says that the indices of `a`, `b`, `c` in `l` are below the
  length of `l`, so all three occur in `l`; the entries of `l` are those of `G.rotAt z`, which are
  edges, that is, numbers below `G.m`.
* `k ≤ (G.rotAt z).length`: for a larger `k` the list `drop k ++ take k` is the same as for
  `k = length` (nothing is dropped any more, everything is taken), namely `G.rotAt z` itself. -/
def k1Tuples (G : Inst) : Array (Nat × Nat × Nat × Nat × Nat) := Id.run do
  let mut out := #[]
  for z in [0:G.n] do
    for k in [0:(G.rotAt z).length + 1] do
      for a in [0:G.m] do
        for b in [0:G.m] do
          for c in [0:G.m] do
            if inOrder ((G.rotAt z).drop k ++ (G.rotAt z).take k) a b c then
              out := out.push (z, a, b, c, k)
  return out

/-- Every instance of (K1) for the cut edge `r`: the tuples of `k1Tuples` for which all hypotheses hold. -/
def checkK1 (P : Pattern G) (r : Nat) (tuples : Array (Nat × Nat × Nat × Nat × Nat)) (t : Tally) : Tally := Id.run do
  let mut t := t
  for (z, a, b, c, k) in tuples do
    if decide (K1Hyp G r z a b c k) then
      t := t.add (decide (K1Concl P r z a b c)) fun _ =>
        s!"(K1) r={r} z={z} a={a} b={b} c={c} k={k}: E(b,z) in (E(a,z), E(c,z)) is false"
  return t

/-! ### (K2) -/

/-- Every instance of (K2) for the cut edge `r`.

Why these ranges suffice: `e1, e2, f1, f2 < G.m` are hypotheses of (K2).  `z` is an end of `e1` and
`w` is an end of `f1` (hypotheses `G.isAt e1 z`, `G.isAt f1 w`), and the ends of the edges are below
`G.n` (tested by `problems`).  A step `continue` below leaves out only tuples for which one of the
hypotheses of (K2) is false; for the tuples that remain, all hypotheses are tested once more as
they stand in `Spec.lean`. -/
def checkK2 (P : Pattern G) (r : Nat) (t : Tally) : Tally := Id.run do
  let mut t := t
  for z in [0:G.n] do
    if z = G.tail r ∨ z = G.head r then continue          -- hypotheses z ≠ tail r, z ≠ head r
    for e1 in [0:G.m] do
      if !G.isAt e1 z then continue                        -- hypothesis isAt e1 z
      for e2 in [0:G.m] do
        if !G.isAt e2 z then continue                      -- hypothesis isAt e2 z
        for w in [0:G.n] do
          if w = G.tail r ∨ w = G.head r then continue    -- hypotheses w ≠ tail r, w ≠ head r
          for f1 in [0:G.m] do
            if !G.isAt f1 w then continue                  -- hypothesis isAt f1 w
            for f2 in [0:G.m] do
              if decide (K2Hyp G r z w e1 e2 f1 f2) then
                let lhs := K2Lhs P r z w e1 e2 f1 f2
                let rhs := K2Rhs P r z w e1 e2 f1 f2
                t := t.add (lhs == rhs) fun _ =>
                  s!"(K2) r={r} z={z} w={w} e1={e1} e2={e2} f1={f1} f2={f2}: sum of the four terms = {lhs}, right-hand side = {rhs}"
  return t

/-! ### (T) -/

/-- The points that can be coloured points of an edge.  A point `cross f` with `f ≥ G.m` is never a
coloured point: `isPt` asks for `f < G.m`. -/
def points (G : Inst) : List Pt := [Pt.tail, Pt.head] ++ (List.range G.m).map Pt.cross

def ptText : Pt → String
  | .tail => "tail"
  | .head => "head"
  | .cross f => s!"cross {f}"

/-- Every instance of (T) for the triangle `(u; e1, e2; r)` and the colouring `c`.  The second number
counts the instances whose right-hand side is true (an odd number of sides between the two points,
so that the colours must differ): if there were none, the test would say little.

Why these ranges suffice: `e < G.m` is a hypothesis, and `p`, `q` must be coloured points
(hypotheses `isPt`), which are among `points G`.  A step `continue` leaves out only tuples for which
a hypothesis of (T) is false. -/
def checkTriangle (P : Pattern G) (c : Colouring) (u e1 e2 r : Nat) (t : Tally) (odd : Nat) : Tally × Nat := Id.run do
  let mut t := t
  let mut odd := odd
  for e in [0:G.m] do
    if e = e1 ∨ e = e2 ∨ e = r then continue               -- hypotheses e ≠ e1, e ≠ e2, e ≠ r
    for p in points G do
      if !isPt G u e1 e2 r e p then continue               -- hypothesis isPt p
      for q in points G do
        if decide (THyp P u e1 e2 r e p q) then
          let lhs := TLhs G c e p q
          let rhs := TRhs P u e1 e2 r e p q
          if rhs then odd := odd + 1
          t := t.add (lhs == rhs) fun _ =>
            s!"(T) triangle u={u} e1={e1} e2={e2} r={r}, edge e={e}, p={ptText p}, q={ptText q}: " ++
            s!"colours {c.at G e p}, {c.at G e q}; sides met between p and q: " ++
            s!"e1 {sideCounts P u e1 e2 r e p q e1}, e2 {sideCounts P u e1 e2 r e p q e2}, r {sideCounts P u e1 e2 r e p q r}"
  return (t, odd)

/-! ### One pattern -/

/-- The colourings of the file: the triangle `(u, e1, e2, r)` with `e1 < e2`, and its colouring. -/
abbrev Colourings := List ((Nat × Nat × Nat × Nat) × Colouring)

structure Report where
  k1 : Tally := {}
  k2 : Tally := {}
  /-- failing instances of (K1) and (K2) for each cut edge -/
  perCut : Array Nat := #[]
  triangles : Nat := 0
  coloured : Nat := 0
  confirmed : Nat := 0
  t : Tally := {}
  /-- instances of (T) whose right-hand side is true -/
  odd : Nat := 0

/-- Every instance of (K1), (K2) and (T) for the pattern of the data `d` on `G`.

The ranges: `Satisfies` asks for `K1 P r` and `K2 P r` for `r < G.m` only.  A triangle
`(u; e1, e2; r)` has `e1, e2, r < G.m` by `IsTriangle`, and `u` is an end of `e1`, hence below `G.n`
(tested by `problems`).  `IsTriangle` does not order `e1` and `e2`, so both `(u; e1, e2; r)` and
`(u; e2, e1; r)` are triangles, and both are checked; the file gives one colouring for the two. -/
def checkAll (G : Inst) (d : Data) (cols : Colourings) : Report := Id.run do
  let P : Pattern G := d.toPattern G
  let mut rep : Report := {}
  let tuples := k1Tuples G
  for r in [0:G.m] do
    let before := rep.k1.fails + rep.k2.fails
    rep := { rep with k1 := checkK1 P r tuples rep.k1 }
    rep := { rep with k2 := checkK2 P r rep.k2 }
    rep := { rep with perCut := rep.perCut.push (rep.k1.fails + rep.k2.fails - before) }
  for u in [0:G.n] do
    for e1 in [0:G.m] do
      for e2 in [0:G.m] do
        for r in [0:G.m] do
          if decide (IsTriangle G u e1 e2 r) then
            rep := { rep with triangles := rep.triangles + 1 }
            match cols.lookup (u, min e1 e2, max e1 e2, r) with
            | none => pure ()
            | some c =>
              let before := rep.t.fails
              let (t, odd) := checkTriangle P c u e1 e2 r rep.t rep.odd
              rep := { rep with t := t, odd := odd, coloured := rep.coloured + 1 }
              if rep.t.fails = before then rep := { rep with confirmed := rep.confirmed + 1 }
  return rep

/-- What `Spec.lean` takes for granted about the graph, and what the ranges above need: an `Inst` is
any list of pairs of numbers with any lists as rotations, and the statements of `Spec.lean` say what
the paper says only if it is a graph with a rotation system.  An empty answer means: no problem. -/
def graphProblems (G : Inst) : List String :=
  (if (List.range G.m).all (fun e => G.tail e < G.n && G.head e < G.n && G.tail e != G.head e) then []
    else ["an edge has an end that is no vertex, or is a loop"]) ++
  (if (List.range G.m).all (fun e => (List.range e).all (fun f =>
      !((G.tail e == G.tail f && G.head e == G.head f) || (G.tail e == G.head f && G.head e == G.tail f)))) then []
    else ["two edges have the same ends"]) ++
  (if G.rot.all (fun p => decide (p.1 < G.n) && p.2.all (fun e => decide (e < G.m))) then []
    else ["a rotation is given at a number that is no vertex, or contains a number that is no edge"]) ++
  (if (List.range G.n).all (fun z => (G.rotAt z).mergeSort == G.edgesAt z) then []
    else ["the rotation at a vertex is not a list of the edges at that vertex, each once"]) ++
  (if (List.range G.n).all (fun z => decide ((G.edgesAt z).length ≤ 2) || (G.rot.lookup z).isSome) then []
    else ["no rotation is given at a vertex of degree above 2"])

/-- The same for the data: what makes the lists of the file a pattern in the sense of the paper. -/
def problems (G : Inst) (d : Data) (given : Nat → Nat → Bool) (cols : Colourings) : List String :=
  graphProblems G ++
  (if (List.range G.m).all (fun e => (d.order e).mergeSort == G.part e) then []
    else ["the list of an edge is not a list of the edges independent of it, each once"]) ++
  (if (List.range G.m).all (fun e => (List.range G.m).all (fun f =>
      given e f == (decide (e < f) && G.indep e f))) then []
    else ["the signs are not given exactly for the independent pairs e < f"]) ++
  (if cols.all (fun tc => decide (tc.1.2.1 < tc.1.2.2.1) && decide (IsTriangle G tc.1.1 tc.1.2.1 tc.1.2.2.1 tc.1.2.2.2)) then []
    else ["a colouring is given for something that is no triangle (u; e1, e2; r) with e1 < e2"])

/-! ### The same once more, with a proof

The functions above count the instances and print the failing ones; that they leave out no instance
is argued in their comments.  The functions below only answer yes or no, and for them it is proved:
if the answer is yes, the pattern of the data satisfies (T) and (K) as `Spec.lean` states them
(`satisfies_of_allOk`).  The program prints both answers, and `tests/spec_check.py` compares them. -/

/-- What the ranges need: the ends of the edges are vertices, and rotations are given at vertices only. -/
def rangesOk (G : Inst) : Bool :=
  (List.range G.m).all (fun e => decide (G.tail e < G.n) && decide (G.head e < G.n)) &&
  G.rot.all (fun p => decide (p.1 < G.n))

/-- An end of an edge is a vertex. -/
theorem isAt_lt (hw : rangesOk G = true) {e z : Nat} (he : e < G.m) (h : G.isAt e z = true) : z < G.n := by
  unfold rangesOk at hw
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hw
  have := hw.1 e he
  unfold Inst.isAt at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  omega

/-- At a number that is no vertex there are no edges. -/
theorem rotAt_nil (hw : rangesOk G = true) {z : Nat} (hz : G.n ≤ z) : G.rotAt z = [] := by
  unfold Inst.rotAt
  cases hl : G.rot.lookup z with
  | some l =>
    exfalso
    obtain ⟨l1, l2, heq, _⟩ := List.lookup_eq_some_iff.mp hl
    have hmem : (z, l) ∈ G.rot := by rw [heq]; simp
    unfold rangesOk at hw
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
    have := hw.2 (z, l) hmem
    omega
  | none =>
    simp only [Option.getD_none]
    unfold Inst.edgesAt
    rw [List.filter_eq_nil_iff]
    intro e he hat
    have := isAt_lt hw (List.mem_range.mp he) hat
    omega

/-- (K1) for the cut edge `r`, yes or no: for every vertex `z` not on `r` and every starting point
`k` of the rotation at `z`, every three entries `a, b, c` of the rotation that stand in this order. -/
def allK1 (P : Pattern G) (r : Nat) : Bool :=
  (List.range G.n).all fun z => decide (z = G.tail r) || decide (z = G.head r) ||
    (List.range ((G.rotAt z).length + 1)).all fun k =>
      ((G.rotAt z).drop k ++ (G.rotAt z).take k).all fun a =>
      ((G.rotAt z).drop k ++ (G.rotAt z).take k).all fun b =>
      ((G.rotAt z).drop k ++ (G.rotAt z).take k).all fun c =>
        !inOrder ((G.rotAt z).drop k ++ (G.rotAt z).take k) a b c || inside P r (a, z) (c, z) (b, z)

theorem K1_of_allK1 (hw : rangesOk G = true) (P : Pattern G) (r : Nat) (h : allK1 P r = true) : K1 P r := by
  intro z a b c k hz1 hz2 hin
  -- `z` is a vertex: at other numbers the rotation is empty, and nothing is in order in the empty list
  have hzn : z < G.n := by
    apply Nat.lt_of_not_le
    intro hge
    rw [rotAt_nil hw hge] at hin
    simp [inOrder] at hin
  -- a starting point behind the end of the list gives the same list as the end of the list
  have hk : ∃ k', k' ≤ (G.rotAt z).length ∧
      (G.rotAt z).drop k ++ (G.rotAt z).take k = (G.rotAt z).drop k' ++ (G.rotAt z).take k' := by
    by_cases hk : k ≤ (G.rotAt z).length
    · exact ⟨k, hk, rfl⟩
    · refine ⟨(G.rotAt z).length, Nat.le_refl _, ?_⟩
      rw [List.drop_eq_nil_of_le (by omega), List.take_of_length_le (by omega), List.drop_length, List.take_length]
  obtain ⟨k', hk', heq⟩ := hk
  rw [heq] at hin
  -- `a, b, c` occur in the list
  have hmem : a ∈ (G.rotAt z).drop k' ++ (G.rotAt z).take k' ∧ b ∈ (G.rotAt z).drop k' ++ (G.rotAt z).take k' ∧
      c ∈ (G.rotAt z).drop k' ++ (G.rotAt z).take k' := by
    have hin' := hin
    unfold inOrder at hin'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hin'
    obtain ⟨⟨h1, h2⟩, h3⟩ := hin'
    exact ⟨List.idxOf_lt_length_iff.mp (by omega), List.idxOf_lt_length_iff.mp (by omega), List.idxOf_lt_length_iff.mp h3⟩
  unfold allK1 at h
  have h := List.all_eq_true.mp h z (List.mem_range.mpr hzn)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · exact absurd h hz1
  · exact absurd h hz2
  · have h := List.all_eq_true.mp h k' (List.mem_range.mpr (by omega))
    have h := List.all_eq_true.mp h a hmem.1
    have h := List.all_eq_true.mp h b hmem.2.1
    have h := List.all_eq_true.mp h c hmem.2.2
    rw [hin] at h
    simpa using h

/-- (K2) for the cut edge `r`, yes or no.  A test `!G.isAt ..` passes over tuples for which that
hypothesis of (K2) is false. -/
def allK2 (P : Pattern G) (r : Nat) : Bool :=
  (List.range G.n).all fun z => (List.range G.m).all fun e1 => !G.isAt e1 z ||
    (List.range G.m).all fun e2 => !G.isAt e2 z ||
      (List.range G.n).all fun w => (List.range G.m).all fun f1 => !G.isAt f1 w ||
        (List.range G.m).all fun f2 =>
          decide (K2Hyp G r z w e1 e2 f1 f2 → K2Lhs P r z w e1 e2 f1 f2 = K2Rhs P r z w e1 e2 f1 f2)

theorem K2_of_allK2 (hw : rangesOk G = true) (P : Pattern G) (r : Nat) (h : allK2 P r = true) : K2 P r := by
  rw [K2_iff]
  intro z w e1 e2 f1 f2 hyp
  have ⟨he1, he2, hf1, hf2, _, _, _, _, _, _, _, ha1, ha2, hb1, hb2⟩ := hyp
  -- `z` and `w` are ends of edges, hence vertices
  have hz := isAt_lt hw he1 ha1
  have hwn := isAt_lt hw hf1 hb1
  unfold allK2 at h
  have h := List.all_eq_true.mp h z (List.mem_range.mpr hz)
  have h := List.all_eq_true.mp h e1 (List.mem_range.mpr he1)
  rw [ha1] at h
  simp only [Bool.not_true, Bool.false_or] at h
  have h := List.all_eq_true.mp h e2 (List.mem_range.mpr he2)
  rw [ha2] at h
  simp only [Bool.not_true, Bool.false_or] at h
  have h := List.all_eq_true.mp h w (List.mem_range.mpr hwn)
  have h := List.all_eq_true.mp h f1 (List.mem_range.mpr hf1)
  rw [hb1] at h
  simp only [Bool.not_true, Bool.false_or] at h
  have h := List.all_eq_true.mp h f2 (List.mem_range.mpr hf2)
  exact (of_decide_eq_true h) hyp

/-- A coloured point is one of `points G`. -/
theorem mem_points {u e1 e2 r e : Nat} {p : Pt} (h : isPt G u e1 e2 r e p = true) : p ∈ points G := by
  unfold points
  cases p with
  | tail => simp
  | head => simp
  | cross f =>
    unfold isPt at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact List.mem_append_right _ (List.mem_map.mpr ⟨f, List.mem_range.mpr h.1.1.1.1, rfl⟩)

/-- (T) for the triangle `(u; e1, e2; r)` with the colouring `c`, yes or no. -/
def allT (P : Pattern G) (c : Colouring) (u e1 e2 r : Nat) : Bool :=
  (List.range G.m).all fun e => decide (e = e1) || decide (e = e2) || decide (e = r) ||
    (points G).all fun p => !isPt G u e1 e2 r e p ||
      (points G).all fun q =>
        decide (THyp P u e1 e2 r e p q → TLhs G c e p q = TRhs P u e1 e2 r e p q)

theorem T_of_allT (P : Pattern G) (c : Colouring) (u e1 e2 r : Nat) (h : allT P c u e1 e2 r = true) :
    T P u e1 e2 r := by
  apply T_of_colouring P c
  intro e p q hyp
  have ⟨he, hne1, hne2, hne3, hp, hq, _⟩ := hyp
  unfold allT at h
  have h := List.all_eq_true.mp h e (List.mem_range.mpr he)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((h | h) | h) | h
  · exact absurd h hne1
  · exact absurd h hne2
  · exact absurd h hne3
  · have h := List.all_eq_true.mp h p (mem_points hp)
    rw [hp] at h
    simp only [Bool.not_true, Bool.false_or] at h
    have h := List.all_eq_true.mp h q (mem_points hq)
    exact (of_decide_eq_true h) hyp

/-- Every triangle has a colouring in the file for which (T) holds, yes or no. -/
def allTriangles (P : Pattern G) (cols : Colourings) : Bool :=
  (List.range G.n).all fun u => (List.range G.m).all fun e1 => (List.range G.m).all fun e2 =>
  (List.range G.m).all fun r => !decide (IsTriangle G u e1 e2 r) ||
    match cols.lookup (u, min e1 e2, max e1 e2, r) with
    | none => false
    | some c => allT P c u e1 e2 r

theorem T_of_allTriangles (hw : rangesOk G = true) (P : Pattern G) (cols : Colourings)
    (h : allTriangles P cols = true) (u e1 e2 r : Nat) (ht : IsTriangle G u e1 e2 r) : T P u e1 e2 r := by
  have ⟨he1, he2, hr, _, ha1, _, _, _⟩ := ht
  have hu := isAt_lt hw he1 ha1
  unfold allTriangles at h
  have h := List.all_eq_true.mp h u (List.mem_range.mpr hu)
  have h := List.all_eq_true.mp h e1 (List.mem_range.mpr he1)
  have h := List.all_eq_true.mp h e2 (List.mem_range.mpr he2)
  have h := List.all_eq_true.mp h r (List.mem_range.mpr hr)
  rw [decide_eq_true ht] at h
  simp only [Bool.not_true, Bool.false_or] at h
  cases hc : cols.lookup (u, min e1 e2, max e1 e2, r) with
  | none => rw [hc] at h; exact absurd h (by simp)
  | some c => rw [hc] at h; exact T_of_allT P c u e1 e2 r h

/-- The whole check, yes or no. -/
def allOk (G : Inst) (d : Data) (cols : Colourings) : Bool :=
  rangesOk G &&
  (List.range G.m).all (fun r => allK1 (d.toPattern G) r && allK2 (d.toPattern G) r) &&
  allTriangles (d.toPattern G) cols

/-- If the answer is yes, the pattern of the data satisfies (T) and (K) in the sense of `Spec.lean`. -/
theorem satisfies_of_allOk (G : Inst) (d : Data) (cols : Colourings) (h : allOk G d cols = true) :
    Satisfies (d.toPattern G) := by
  unfold allOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hw, hk⟩, ht⟩ := h
  have hk := fun r (hr : r < G.m) => Bool.and_eq_true_iff.mp (List.all_eq_true.mp hk r (List.mem_range.mpr hr))
  exact {
    k1 := fun r hr => K1_of_allK1 hw _ r (hk r hr).1
    k2 := fun r hr => K2_of_allK2 hw _ r (hk r hr).2
    t := T_of_allTriangles hw _ cols ht }

/-! ### Three patterns for which `Satisfies` is a theorem

For three small patterns the answer of `allOk` is computed by Lean's kernel and not by the compiled
program (`by decide +kernel`).  So `Satisfies` is proved for them without trusting the compiler; in
particular it is not a condition that no pattern satisfies.  The patterns are solutions of the
formulas, as `tests/common.py` finds them: the first one for the 5-cycle (the pentagram or its
mirror image), the first one for the 5-cycle with one more edge, where (K1) says something, and the
first one for the 7-cycle in which a triangle needs both colours.  For these graphs the formulas
have exactly as many solutions as the graph has thrackles (test 1 of the README). -/

/-- signs `+1` at the pairs of `plus`, and the lists of crossing edges -/
def dataOf (plus : List (Nat × Nat)) (orders : List (List Nat)) : Data :=
  { sign := fun e f => plus.contains (e, f), order := fun e => orders.getD e [] }

/-- the colour "true" at the vertices `vs` and at the crossings `xs` -/
def colouringOf (vs : List Nat) (xs : List (Nat × Nat)) : Colouring :=
  { v := fun z => vs.contains z, x := fun a b => xs.contains (a, b) }

/-- The 5-cycle. -/
def pentagon : Inst :=
  { n := 5, edges := #[(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)],
    rot := [] }

/-- signs `+1` at the pairs listed (`-1` at the other independent pairs `e < f`), and the orders -/
def pentagonData : Data :=
  dataOf [(0, 2), (1, 3), (2, 4)]
    [[2, 3], [3, 4], [4, 0], [0, 1], [1, 2]]

/-- a colouring for each of the 5 triangles -/
def pentagonCols : Colourings :=
  [((0, 0, 4, 2), colouringOf [] []),
   ((1, 0, 1, 3), colouringOf [] []),
   ((2, 1, 2, 4), colouringOf [] []),
   ((3, 2, 3, 0), colouringOf [] []),
   ((4, 3, 4, 1), colouringOf [] [])]

/-- The 5-cycle with an edge at the vertex 0; the rotation at 0. -/
def pentagonTail : Inst :=
  { n := 6, edges := #[(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5)],
    rot := [(0, [0, 4, 5])] }

/-- signs `+1` at the pairs listed (`-1` at the other independent pairs `e < f`), and the orders -/
def pentagonTailData : Data :=
  dataOf [(0, 2), (1, 3), (1, 5), (2, 4), (3, 5)]
    [[2, 3], [5, 3, 4], [4, 5, 0], [0, 5, 1], [1, 2], [2, 3, 1]]

/-- a colouring for each of the 11 triangles -/
def pentagonTailCols : Colourings :=
  [((0, 0, 4, 2), colouringOf [] []),
   ((0, 0, 5, 2), colouringOf [] []),
   ((0, 0, 5, 3), colouringOf [] []),
   ((0, 4, 5, 1), colouringOf [] []),
   ((0, 4, 5, 2), colouringOf [] []),
   ((1, 0, 1, 3), colouringOf [] []),
   ((2, 1, 2, 4), colouringOf [] []),
   ((2, 1, 2, 5), colouringOf [] []),
   ((3, 2, 3, 0), colouringOf [] []),
   ((3, 2, 3, 5), colouringOf [] []),
   ((4, 3, 4, 1), colouringOf [] [])]

/-- The 7-cycle. -/
def heptagon : Inst :=
  { n := 7, edges := #[(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 0)],
    rot := [] }

/-- signs `+1` at the pairs listed (`-1` at the other independent pairs `e < f`), and the orders -/
def heptagonData : Data :=
  dataOf [(0, 3), (0, 4), (1, 4), (1, 5), (2, 6), (3, 5), (4, 6)]
    [[4, 5, 2, 3], [3, 5, 6, 4], [4, 6, 5, 0], [0, 1, 5, 6], [6, 0, 1, 2], [0, 3, 1, 2], [2, 1, 3, 4]]

/-- a colouring for each of the 21 triangles -/
def heptagonCols : Colourings :=
  [((0, 0, 6, 2), colouringOf [2, 4, 5, 6] [(1, 4)]),
   ((0, 0, 6, 3), colouringOf [2, 4, 5, 6] [(1, 4), (1, 5), (2, 4), (2, 5)]),
   ((0, 0, 6, 4), colouringOf [] []),
   ((1, 0, 1, 3), colouringOf [] []),
   ((1, 0, 1, 4), colouringOf [0, 3, 4] [(3, 5), (3, 6)]),
   ((1, 0, 1, 5), colouringOf [3] []),
   ((2, 1, 2, 4), colouringOf [] []),
   ((2, 1, 2, 5), colouringOf [] []),
   ((2, 1, 2, 6), colouringOf [] []),
   ((3, 2, 3, 0), colouringOf [] []),
   ((3, 2, 3, 5), colouringOf [] []),
   ((3, 2, 3, 6), colouringOf [] [(1, 5)]),
   ((4, 3, 4, 0), colouringOf [0, 2, 5, 6] [(1, 5), (1, 6), (2, 5), (2, 6)]),
   ((4, 3, 4, 1), colouringOf [1, 2, 3, 5, 6] [(0, 2), (0, 5), (2, 5), (2, 6)]),
   ((4, 3, 4, 6), colouringOf [] []),
   ((5, 4, 5, 0), colouringOf [2] []),
   ((5, 4, 5, 1), colouringOf [1, 3, 6] [(0, 2), (0, 3), (2, 6)]),
   ((5, 4, 5, 2), colouringOf [1, 3, 6] [(0, 3), (1, 3)]),
   ((6, 5, 6, 1), colouringOf [] []),
   ((6, 5, 6, 2), colouringOf [] []),
   ((6, 5, 6, 3), colouringOf [] [])]

theorem pentagon_satisfies : Satisfies (pentagonData.toPattern pentagon) :=
  satisfies_of_allOk pentagon pentagonData pentagonCols (by decide +kernel)

theorem pentagonTail_satisfies : Satisfies (pentagonTailData.toPattern pentagonTail) :=
  satisfies_of_allOk pentagonTail pentagonTailData pentagonTailCols (by decide +kernel)

theorem heptagon_satisfies : Satisfies (heptagonData.toPattern heptagon) :=
  satisfies_of_allOk heptagon heptagonData heptagonCols (by decide +kernel)

/-! ### Reading the file -/

/-- The records of one pattern. -/
structure Raw where
  name : String := ""
  n : Nat := 0
  edges : Array (Nat × Nat) := #[]
  rot : List (Nat × List Nat) := []
  signs : List (Nat × Nat × Bool) := []
  orders : List (Nat × List Nat) := []
  tris : List ((Nat × Nat × Nat × Nat) × (List Nat × List (Nat × Nat))) := []

/-- consecutive pairs of a list -/
def pairUp : List Nat → List (Nat × Nat)
  | a :: b :: l => (a, b) :: pairUp l
  | _ => []

/-- consecutive triples of a list -/
def tripleUp : List Nat → List (Nat × Nat × Nat)
  | a :: b :: c :: l => (a, b, c) :: tripleUp l
  | _ => []

/-- a Boolean table on pairs of numbers below `m`, true at the given pairs -/
def tableOf (m : Nat) (l : List (Nat × Nat)) : Array Bool :=
  l.foldl (fun t ab => if ab.1 < m ∧ ab.2 < m then t.setIfInBounds (ab.1 * m + ab.2) true else t) (Array.replicate (m * m) false)

def lookupTable (m : Nat) (t : Array Bool) (a b : Nat) : Bool :=
  decide (a < m) && decide (b < m) && t.getD (a * m + b) false

/-- Check the pattern of the records and print the result; the answer says whether the records were in order. -/
def finish (raw : Raw) : IO Bool := do
  let G : Inst := { n := raw.n, edges := raw.edges, rot := raw.rot }
  let m := G.m
  let signTable := tableOf m ((raw.signs.filter (fun s => s.2.2)).map (fun s => (s.1, s.2.1)))
  let givenTable := tableOf m (raw.signs.map (fun s => (s.1, s.2.1)))
  let orders : Array (List Nat) :=
    raw.orders.foldl (fun t ef => t.setIfInBounds ef.1 ef.2) (Array.replicate m [])
  let d : Data := { sign := lookupTable m signTable, order := fun e => orders.getD e [] }
  let cols : Colourings := raw.tris.map (fun tc =>
    let vt : Array Bool := tc.2.1.foldl (fun t z => t.setIfInBounds z true) (Array.replicate raw.n false)
    let xt := tableOf m tc.2.2
    (tc.1, { v := fun z => vt.getD z false, x := lookupTable m xt }))
  let bad := problems G d (lookupTable m givenTable) cols ++
    (if raw.signs.length = (raw.signs.map (fun s => (s.1, s.2.1))).eraseDups.length then [] else ["a sign is given twice"]) ++
    (if raw.orders.length = m ∧ (raw.orders.map (·.1)).eraseDups.length = m then [] else ["not exactly one list for every edge"])
  if !bad.isEmpty then
    IO.println s!"ERROR {raw.name} | {"; ".intercalate bad}"
    return false
  let rep := checkAll G d cols
  for line in rep.k1.first ++ rep.k2.first ++ rep.t.first do
    IO.println s!"FAIL {raw.name} | {line}"
  -- the answers of the proved functions: the whole check, and (K1) and (K2) for each cut edge
  let P : Pattern G := d.toPattern G
  let cuts := (List.range m).map (fun r => if allK1 P r && allK2 P r then "1" else "0")
  IO.println (s!"RESULT {raw.name} | K1 {rep.k1.text} | K2 {rep.k2.text} | Kr {" ".intercalate (rep.perCut.toList.map toString)}" ++
    s!" | TRI {rep.triangles} {rep.coloured} {rep.confirmed} | T {rep.t.text} {rep.odd}" ++
    s!" | PROVED {if allOk G d cols then 1 else 0} {" ".intercalate cuts}")
  return true

end SpecCheck
end Thrackle

open Thrackle SpecCheck in
def main (args : List String) : IO UInt32 := do
  match args with
  | ["instances"] =>
    -- the graphs of the theorem (`instances` of Graphs.lean): are they graphs with rotation systems?
    let mut cases := 0
    let mut bad := 0
    for N in [5:17] do
      for (name, G) in instances N do
        cases := cases + 1
        let ps := graphProblems G ++ (if rangesOk G then [] else ["rangesOk is false"]) ++
          (if G.n = N ∧ G.m = N + 1 then [] else ["not N vertices and N + 1 edges"])
        if !ps.isEmpty then
          bad := bad + 1
          IO.println s!"ERROR n{N}/{name} | {"; ".intercalate ps}"
    IO.println s!"INSTANCES {cases} with a problem {bad}"
    return (if bad = 0 then 0 else 1)
  | [path] =>
    let h ← IO.FS.Handle.mk path IO.FS.Mode.read
    let mut raw : Raw := {}
    let mut errors := 0
    let mut patterns := 0
    repeat
      let line ← h.getLine
      if line.isEmpty then break
      let toks := (line.splitOn " ").map (fun s => s.trimAscii.toString) |>.filter (fun s => !s.isEmpty)
      match toks with
      | "pattern" :: name => raw := { name := " ".intercalate name }
      | "n" :: [n] => raw := { raw with n := n.toNat! }
      | "edges" :: l => raw := { raw with edges := (pairUp (l.map String.toNat!)).toArray }
      | "rot" :: v :: l => raw := { raw with rot := raw.rot ++ [(v.toNat!, l.map String.toNat!)] }
      | "signs" :: l => raw := { raw with signs := raw.signs ++ (tripleUp (l.map String.toNat!)).map (fun s => (s.1, s.2.1, s.2.2 == 1)) }
      | "order" :: e :: l => raw := { raw with orders := raw.orders ++ [(e.toNat!, l.map String.toNat!)] }
      | "tri" :: u :: e1 :: e2 :: r :: k :: l =>
        let nums := l.map String.toNat!
        raw := { raw with tris := ((u.toNat!, e1.toNat!, e2.toNat!, r.toNat!), (nums.take k.toNat!, pairUp (nums.drop k.toNat!))) :: raw.tris }
      | ["end"] =>
        patterns := patterns + 1
        if !(← finish raw) then errors := errors + 1
        raw := {}
      | [] => pure ()
      | _ => IO.eprintln s!"line not understood: {line}"; errors := errors + 1
    IO.println s!"DONE patterns {patterns} errors {errors}"
    return (if errors = 0 then 0 else 2)
  | _ =>
    IO.eprintln "usage: speccheck FILE\n       speccheck instances"
    return 2

#print axioms Thrackle.SpecCheck.Data.pos_inj
#print axioms Thrackle.SpecCheck.Data.toPattern
#print axioms Thrackle.SpecCheck.K1_iff
#print axioms Thrackle.SpecCheck.K2_iff
#print axioms Thrackle.SpecCheck.T_of_colouring
#print axioms Thrackle.SpecCheck.satisfies_of_instances
#print axioms Thrackle.SpecCheck.satisfies_of_allOk
#print axioms Thrackle.SpecCheck.pentagon_satisfies
#print axioms Thrackle.SpecCheck.pentagonTail_satisfies
#print axioms Thrackle.SpecCheck.heptagon_satisfies
