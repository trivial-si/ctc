/-
Conditions (K) and (T) as expressions: the Lean counterpart of `thrackle/conditions.py`.

The statements are made in the order in which the Python program makes them, operation by
operation, so that the nodes get the same numbers and the formula comes out byte for byte the same.
Tests of the form `if ... then (make the statement) else (make nothing)` that the Python program
does not have are always true for the graphs of the paper; they are there so that the proofs know
what is being tested.
-/
import ThrackleFormula.IntExpr
import ThrackleFormula.Graphs

namespace Thrackle

namespace Inst

def m (G : Inst) : Nat := G.edges.size
def tail (G : Inst) (e : Nat) : Nat := (G.edges.getD e (0, 0)).1
def head (G : Inst) (e : Nat) : Nat := (G.edges.getD e (0, 0)).2
/-- the edge `e` has the vertex `u` as an end -/
def isAt (G : Inst) (e u : Nat) : Bool := G.tail e == u || G.head e == u
/-- two different edges without a common end -/
def indep (G : Inst) (e f : Nat) : Bool := e != f && !(G.isAt f (G.tail e)) && !(G.isAt f (G.head e))
/-- `e` has an end on `r` -/
def touches (G : Inst) (r e : Nat) : Bool :=
  G.tail e == G.tail r || G.tail e == G.head r || G.head e == G.tail r || G.head e == G.head r
/-- the end of `e` that lies on `r` (for an edge that has one) -/
def commonEnd (G : Inst) (r e : Nat) : Nat :=
  if G.tail e == G.tail r || G.tail e == G.head r then G.tail e else G.head e
/-- `I(e)`, in increasing order -/
def part (G : Inst) (e : Nat) : List Nat := (List.range G.m).filter (G.indep e)
def edgesAt (G : Inst) (u : Nat) : List Nat := (List.range G.m).filter (fun e => G.isAt e u)
/-- the counterclockwise list of the edges at `u` -/
def rotAt (G : Inst) (u : Nat) : List Nat := (G.rot.lookup u).getD (G.edgesAt u)
/-- the other edges at `u`, counterclockwise, starting after `r` -/
def ccwFrom (G : Inst) (u r : Nat) : List Nat :=
  let lst := G.rotAt u
  let i := lst.idxOf r
  lst.drop (i + 1) ++ lst.take i

end Inst

/-- all pairs of a list, as `itertools.combinations(l, 2)` -/
def pairs {α : Type} : List α → List (α × α)
  | [] => []
  | a :: l => l.map (fun b => (a, b)) ++ pairs l

/-- all triples of a list, as `itertools.combinations(l, 3)` -/
def triples {α : Type} : List α → List (α × α × α)
  | [] => []
  | a :: l => (pairs l).map (fun bc => (a, bc.1, bc.2)) ++ triples l

/-- `a`, `b`, `c` occur in this order in the list -/
def inOrder (l : List Nat) (a b c : Nat) : Bool :=
  decide (l.idxOf a < l.idxOf b) && decide (l.idxOf b < l.idxOf c) && decide (l.idxOf c < l.length)

/-! ### Signs and orders -/

/-- `sgn(e, f)` as a small integer, `+1` or `-1` -/
def sgnI (e f : Nat) : M IExpr :=
  if e < f then mkVar (.s e f) >>= fun s => IExpr.ite s (IExpr.ofInt 1) (IExpr.ofInt (-1))
  else mkVar (.s f e) >>= fun s => IExpr.ite s (IExpr.ofInt (-1)) (IExpr.ofInt 1)

/-- `f <_e g` -/
def before (e f g : Nat) : M Node :=
  if f < g then mkVar (.o e f g) else mkVar (.o e g f) >>= mkNot

/-- The unknowns of the signs and of the orders, made first. -/
def declare (G : Inst) : M Unit := do
  let _ ← ((List.range G.m).flatMap (fun e =>
      ((List.range' (e + 1) (G.m - (e + 1))).filter (G.indep e)).map (fun f => (e, f)))).mapM (fun ef => mkVar (.s ef.1 ef.2))
  let _ ← ((List.range G.m).flatMap (fun e =>
      (pairs (G.part e)).map (fun fg => (e, fg.1, fg.2)))).mapM (fun efg => mkVar (.o efg.1 efg.2.1 efg.2.2))
  pure ()

/-- The orders are linear: no three edges that cross `e` are ordered cyclically. -/
def orderStmt (G : Inst) (e : Nat) (fgh : Nat × Nat × Nat) : M (List Node) :=
  let f := fgh.1; let g := fgh.2.1; let h := fgh.2.2
  if G.indep e f && G.indep e g && G.indep e h && decide (f < g) && decide (g < h) then do
    let a ← mkVar (.o e f g)
    let b ← mkVar (.o e g h)
    let c ← mkVar (.o e f h)
    let na ← mkNot a
    let nb ← mkNot b
    let s1 ← mkOr [na, nb, c]
    let nc ← mkNot c
    let s2 ← mkOr [a, b, nc]
    pure [s1, s2]
  else pure []

/-! ### Condition (K) for the cut edge `r` -/

/-- The end of a leg (Definition 2.4): at a corner, with its place in the list, or on a side of `r`,
where `left` says under which condition it is the left side. -/
inductive Leg where
  | fix (stretch pos : Nat)
  | var (left : Node) (e : Nat)

/-- The legs of the edge `e`, each with the vertex to which it is attached. -/
def legsOf (G : Inst) (r e : Nat) : M (List ((Nat × Nat) × Leg)) :=
  if G.touches r e then
    pure [((e, if G.commonEnd r e == G.tail e then G.head e else G.tail e),
      Leg.fix (if G.commonEnd r e == G.tail r then 3 else 1)
        ((G.ccwFrom (G.commonEnd r e) r).length - (G.ccwFrom (G.commonEnd r e) r).idxOf e))]
  else if G.tail e == G.head e then pure []
  else
    sgnI e r >>= fun s => pure [((e, G.tail e), Leg.var (s.get 1) e), ((e, G.head e), Leg.var (s.get (-1)) e)]

def legs (G : Inst) (r : Nat) : M (List ((Nat × Nat) × Leg)) :=
  ((List.range G.m).filter (fun e => e != r)).mapM (legsOf G r) >>= fun ls => pure ls.flatten

/-- The leg end `P` comes before `Q` in the list of Definition 2.4. -/
def ltLeg (r : Nat) (P Q : Leg) : M Node :=
  match P, Q with
  | .fix s1 p1, .fix s2 p2 => pure (if s1 < s2 ∨ (s1 = s2 ∧ p1 < p2) then tt else ff)
  | .fix s1 _, .var ql _ => mkIte ql (if s1 < 0 then tt else ff) (if s1 < 2 then tt else ff)
  | .var pl _, .fix s2 _ => mkIte pl (if 0 < s2 then tt else ff) (if 2 < s2 then tt else ff)
  | .var pl e, .var ql f =>
    if e == f then mkNot ql >>= fun nq => mkAnd [pl, nq]
    else do
      let bf ← before r e f
      let c1 ← mkAnd [pl, ql]
      let np ← mkNot pl
      let nq ← mkNot ql
      let c2 ← mkAnd [np, nq]
      let nbf ← mkNot bf
      let inner ← mkIte c2 nbf pl
      mkIte c1 bf inner

/-- `c` comes strictly between `a` and `b` on the way from `a` to `b`. -/
def between (r : Nat) (a b c : Leg) : M Node := do
  let ab ← ltLeg r a b
  let ac ← ltLeg r a c
  let cb ← ltLeg r c b
  let both ← mkAnd [ac, cb]
  let either ← mkOr [ac, cb]
  mkIte ab both either

/-- `f` meets the leg of `e` attached to `z`. -/
def onLeg (G : Inst) (r e z f : Nat) : M Node :=
  if G.touches r e then pure tt
  else before e f r >>= fun bf => if z == G.tail e then pure bf else mkNot bf

/-- `+1` if a path that arrives at `v` along `e` (or leaves `v` along `e`, if `outward`) runs in the direction of `e`. -/
def orient (G : Inst) (e v : Nat) (outward : Bool) : Int :=
  let away : Int := if v == G.tail e then 1 else -1
  if outward then away else -away

def lookupLeg (ls : List ((Nat × Nat) × Leg)) (e z : Nat) : Option Leg := ls.lookup (e, z)

/-- (K1) for three edges `a, b, c` at `z` that follow each other in this order in the rotation. -/
def k1Stmt (G : Inst) (r : Nat) (ls : List ((Nat × Nat) × Leg)) (z : Nat) (abc : Nat × Nat × Nat) : M (List Node) :=
  if z != G.tail r && z != G.head r && inOrder (G.rotAt z) abc.1 abc.2.1 abc.2.2 then
    match lookupLeg ls abc.1 z, lookupLeg ls abc.2.2 z, lookupLeg ls abc.2.1 z with
    | some la, some lc, some lb => between r la lc lb >>= fun n => pure [n]
    | _, _, _ => pure []
  else pure []

/-- One term of the sum of (K2). -/
def k2Term (G : Inst) (r z w : Nat) (q : (Nat × Int) × (Nat × Int)) : M IExpr := do
  let l1 ← onLeg G r q.1.1 z q.2.1
  let l2 ← onLeg G r q.2.1 w q.1.1
  let cond ← mkAnd [l1, l2]
  let s ← sgnI q.1.1 q.2.1
  IExpr.ite cond (s.mulConst (q.1.2 * q.2.2)) (IExpr.ofInt 0)

/-- `Sum(terms) if terms else IntVal(0)` -/
def totalOf (terms : List IExpr) : M IExpr := if terms.isEmpty then pure (IExpr.ofInt 0) else IExpr.sum terms

/-- (K2) for the path of `e1, e2` at `z` and the path of `f1, f2` at `w`. -/
def k2Stmt (G : Inst) (r : Nat) (ls : List ((Nat × Nat) × Leg)) (cd : (Nat × Nat × Nat) × (Nat × Nat × Nat)) :
    M (List Node) :=
  let z := cd.1.1; let e1 := cd.1.2.1; let e2 := cd.1.2.2
  let w := cd.2.1; let f1 := cd.2.2.1; let f2 := cd.2.2.2
  if z == w then pure [] else
  if !(z != G.tail r && z != G.head r && w != G.tail r && w != G.head r && e1 != e2 && f1 != f2
      && G.isAt e1 z && G.isAt e2 z && G.isAt f1 w && G.isAt f2 w
      && decide (e1 < G.m) && decide (e2 < G.m) && decide (f1 < G.m) && decide (f2 < G.m)) then pure [] else
  match lookupLeg ls e1 z, lookupLeg ls e2 z, lookupLeg ls f1 w, lookupLeg ls f2 w with
  | some P1, some P2, some Q1, some Q2 => do
    let es : List (Nat × Int) := [(e1, orient G e1 z false), (e2, orient G e2 z true)]
    let fs : List (Nat × Int) := [(f1, orient G f1 w false), (f2, orient G f2 w true)]
    let terms ← ((es.flatMap (fun e => fs.map (fun f => (e, f)))).filter (fun q => G.indep q.1.1 q.2.1)).mapM (k2Term G r z w)
    let i3 ← between r P1 P2 Q1
    let i4 ← between r P1 P2 Q2
    let same ← mkEq i3 i4
    let inner ← IExpr.ite i3 (IExpr.ofInt 1) (IExpr.ofInt (-1))
    let want ← IExpr.ite same (IExpr.ofInt 0) inner
    let total ← totalOf terms
    let st ← IExpr.eqI total want
    pure [st]
  | _, _, _, _ => pure []

/-- `by_vertex`: for every vertex with legs, the edges with a leg there, in the order of the legs. -/
def byVertex (keys : List (Nat × Nat)) : List (Nat × List Nat) :=
  keys.foldl (fun acc ez =>
    if acc.any (fun p => p.1 == ez.2) then acc.map (fun p => if p.1 == ez.2 then (p.1, p.2 ++ [ez.1]) else p)
    else acc ++ [(ez.2, [ez.1])]) []

/-- All statements of (K) for the cut edge `r`. -/
def cutStmts (G : Inst) (r : Nat) : M (List Node) := do
  let ls ← legs G r
  let byV := byVertex (ls.map (fun p => p.1))
  let chords := byV.flatMap (fun zes => (pairs zes.2).map (fun ee => (zes.1, ee.1, ee.2)))
  let k1 ← (byV.flatMap (fun zes =>
      if zes.2.length ≥ 3 then (triples ((G.rotAt zes.1).filter (fun e => zes.2.contains e))).map (fun t => (zes.1, t))
      else [])).mapM (fun zt => k1Stmt G r ls zt.1 zt.2)
  let k2 ← (pairs chords).mapM (k2Stmt G r ls)
  pure (k1.flatten ++ k2.flatten)

/-! ### Condition (T) for the triangle `(u; e1, e2; r)` -/

/-- The colour unknown of the end `z` of the edge `e`: of the vertex `z`, or free if `z = u`. -/
def colourOfEnd (u e1 e2 r z e : Nat) : M Node :=
  if z == u then mkVar (.st u e1 e2 r e) else mkVar (.cv u e1 e2 r z)

/-- The edge `e` meets the edge `s` of the triangle on the triangle (Definition 2.2). -/
def meets (G : Inst) (u e1 e2 r s e : Nat) : M Node :=
  if s == r then do
    let a ← before r e1 e
    let b ← before r e2 e
    mkXor a b
  else if G.tail s == u then before s e r else before s r e

/-- The sides of the triangle that `e` crosses, each with the expression "`e` meets it on the triangle". -/
def hitsOf (G : Inst) (u e1 e2 r e : Nat) : M (List (Nat × Node)) :=
  ([e1, e2, r].filter (G.indep e)).mapM (fun s => meets G u e1 e2 r s e >>= fun h => pure (s, h))

/-- The colour at the crossing of `e` with `f`: the colour at the tail, changed at every side met before `f`. -/
def accTo (e f : Nat) (hits : List (Nat × Node)) (start : Node) : M Node :=
  hits.foldlM (fun acc sh => (before e sh.1 f >>= fun b => mkAnd [sh.2, b]) >>= fun t => mkXor acc t) start

/-- The colour at the head of `e`: the colour at the tail, changed at every side that `e` meets. -/
def accAll (hits : List (Nat × Node)) (start : Node) : M Node :=
  hits.foldlM (fun acc sh => (pure sh.2 : M Node) >>= fun t => mkXor acc t) start

/-- The equation for the crossing of `e` with `f`. -/
def crossEq (u e1 e2 r e : Nat) (hits : List (Nat × Node)) (start : Node) (f : Nat) : M Node := do
  let cin ← mkVar (.cx u e1 e2 r (min e f) (max e f))
  let acc ← accTo e f hits start
  mkEq cin acc

/-- The equations of the triangle along the edge `e`. -/
def triEdge (G : Inst) (u e1 e2 r e : Nat) : M (List Node) :=
  if G.tail e == G.head e then pure [] else do
  let start ← colourOfEnd u e1 e2 r (G.tail e) e
  let hits ← hitsOf G u e1 e2 r e
  let eqs ← ((List.range G.m).filter (fun f => f != e1 && f != e2 && f != r && G.indep e f)).mapM
    (crossEq u e1 e2 r e hits start)
  let acc ← accAll hits start
  let cend ← colourOfEnd u e1 e2 r (G.head e) e
  let last ← mkEq cend acc
  pure (eqs ++ [last])

/-- All statements of (T) for one triangle. -/
def triStmts (G : Inst) (t : Nat × Nat × Nat × Nat) : M (List Node) :=
  let u := t.1; let e1 := t.2.1; let e2 := t.2.2.1; let r := t.2.2.2
  if decide (e1 < G.m) && decide (e2 < G.m) && decide (r < G.m) && e1 != e2 && G.isAt e1 u && G.isAt e2 u
      && G.indep r e1 && G.indep r e2 then
    ((List.range G.m).filter (fun e => e != e1 && e != e2 && e != r)).mapM (triEdge G u e1 e2 r) >>= fun l => pure l.flatten
  else pure []

/-- The triangles: a vertex, two edges at it, and an edge independent of both. -/
def trianglesOf (G : Inst) : List (Nat × Nat × Nat × Nat) :=
  (List.range G.n).flatMap (fun u => (pairs (G.edgesAt u)).flatMap (fun ee =>
    ((List.range G.m).filter (fun r => G.indep r ee.1 && G.indep r ee.2)).map (fun r => (u, ee.1, ee.2, r))))

/-- All statements of the formula, in the order of `thrackle/formula.py`. -/
def statements (G : Inst) : M (List Node) := do
  declare G
  let ord ← ((List.range G.m).flatMap (fun e => (triples (G.part e)).map (fun t => (e, t)))).mapM (fun et => orderStmt G et.1 et.2)
  let cuts ← (List.range G.m).mapM (cutStmts G)
  let tri ← (trianglesOf G).mapM (triStmts G)
  pure (ord.flatten ++ cuts.flatten ++ tri.flatten)

end Thrackle
