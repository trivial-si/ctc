/-
The cases: the Lean counterpart of `thrackle/graphs.py`.

A graph is given by its number of vertices and its edges (tail, head); a rotation system gives, for
the vertices of degree above 2, the counterclockwise list of their edges.
-/

namespace Thrackle

structure Inst where
  n : Nat
  edges : Array (Nat × Nat)
  /-- vertex -> the counterclockwise list of its edges, for the vertices of degree above 2 -/
  rot : List (Nat × List Nat)

/-- Cycles of lengths `p` and `q` with the common vertex 0; the two cycles touch there, or they cross. -/
def figureEight (p q : Nat) : Nat × Array (Nat × Nat) × List (List (Nat × List Nat)) :=
  let a := 0 :: (List.range' 1 (p - 1))
  let b := 0 :: (List.range' p (q - 1))
  let edges := (List.range p).map (fun i => (a[i]!, a[(i + 1) % p]!)) ++ (List.range q).map (fun i => (b[i]!, b[(i + 1) % q]!))
  let a0 := 0; let a1 := p - 1; let b0 := p; let b1 := p + q - 1
  (p + q - 1, edges.toArray, [[(0, [a0, a1, b0, b1])], [(0, [a0, b0, a1, b1])]])

/-- Cycles of lengths `p` and `q` joined by a path of `l` edges; the two rotations at the second vertex of degree 3. -/
def dumbbell (p q l : Nat) : Nat × Array (Nat × Nat) × List (List (Nat × List Nat)) :=
  let cycle1 := (List.range p).map (fun i => (i, (i + 1) % p))
  -- the path: 0 - p - p+1 - ... - p+l-1
  let pathEdges := (List.range l).map (fun j => (if j = 0 then 0 else p + j - 1, p + j))
  let path := (List.range l).map (fun j => p + j)                 -- the numbers of the edges of the path
  let hub2 := if l = 0 then 0 else p + l - 1
  let nxt := p + l
  let cyc := hub2 :: List.range' nxt (q - 1)
  let first := p + l
  let cycle2 := (List.range q).map (fun i => (cyc[i]!, cyc[(i + 1) % q]!))
  let last := p + l + q - 1
  let r1 := [0, p - 1, path[0]!]
  let pl := path[l - 1]!
  (nxt + q - 1, (cycle1 ++ pathEdges ++ cycle2).toArray,
    [[(0, r1), (hub2, [pl, first, last])], [(0, r1), (hub2, [pl, last, first])]])

/-- Vertices 0 and 1 joined by three paths of `a`, `b`, `c` edges; the paths leave the two vertices in
the same cyclic order, or in opposite cyclic orders. -/
def theta (a b c : Nat) : Nat × Array (Nat × Nat) × List (List (Nat × List Nat)) := Id.run do
  let mut n := 2
  let mut edges : Array (Nat × Nat) := #[]
  let mut ends0 : List Nat := []
  let mut ends1 : List Nat := []
  for L in [a, b, c] do
    let mut prev := 0
    for j in List.range L do
      let nxt := if j = L - 1 then 1 else n
      if nxt ≠ 1 then n := n + 1
      edges := edges.push (prev, nxt)
      if j = 0 then ends0 := ends0 ++ [edges.size - 1]
      if j = L - 1 then ends1 := ends1 ++ [edges.size - 1]
      prev := nxt
  return (n, edges, [[(0, ends0), (1, ends1)], [(0, ends0), (1, [ends1[0]!, ends1[2]!, ends1[1]!])]])

/-- All figure-eights, dumbbells and theta graphs with exactly `N` vertices and without a cycle of
length 4, each with its name in the files (a figure-eight is called "wedge" there). -/
def cases (N : Nat) : List (String × (Nat × Array (Nat × Nat) × List (List (Nat × List Nat)))) := Id.run do
  let mut out := []
  for p in List.range' 3 (N - 3) do                       -- figure-eights: p + q - 1 = N
    let q := N + 1 - p
    if p ≤ q ∧ q ≥ 3 ∧ p ≠ 4 ∧ q ≠ 4 then out := out ++ [(s!"wedge_{p}_{q}", figureEight p q)]
  for p in List.range' 3 (N - 3) do                       -- dumbbells: p + q + l - 1 = N
    for q in List.range' p (N - p) do
      if N + 1 ≥ p + q + 1 ∧ p ≠ 4 ∧ q ≠ 4 then
        let l := N + 1 - p - q
        out := out ++ [(s!"dumbbell_{p}_{q}_{l}", dumbbell p q l)]
  for a in List.range' 1 (N - 1) do                       -- theta graphs: a + b + c - 1 = N
    for b in List.range' a (N - a) do
      if N + 1 ≥ a + b then
        let c := N + 1 - a - b
        if c ≥ b ∧ ¬ (a = 1 ∧ b = 1) ∧ a + b ≠ 4 ∧ a + c ≠ 4 ∧ b + c ≠ 4 then
          out := out ++ [(s!"theta_{a}_{b}_{c}", theta a b c)]
  return out

/-- The cases with `N` vertices, each with its two rotation systems: (name, graph with rotation system). -/
def instances (N : Nat) : List (String × Inst) :=
  (cases N).flatMap (fun (name, n, edges, rots) =>
    rots.zipIdx.map (fun (rot, k) => (s!"{name}_rot{k}", { n := n, edges := edges, rot := rot })))

end Thrackle
