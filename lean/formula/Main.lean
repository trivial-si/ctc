/-
formula write OUTDIR N ...
    writes OUTDIR/nN/NAME.cnf for every case with N vertices: the formulas of the paper, byte for
    byte those of the Python program (compare with data/SHA256SUMS).

formula check N NAME PROOF.lrat
    builds the formula of the case NAME with N vertices inside the program, and runs the LRAT
    checker of Lean's standard library on it and on the proof.  By the theorem
    `Thrackle.no_pattern_of_lrat` (ThrackleFormula/Theorem.lean) the answer "s VERIFIED" means: no
    abstract pattern on that graph with that rotation system satisfies (K) and (T).
    No formula file is read, so no parser of formulas has to be trusted.
-/
import ThrackleFormula
import Std.Tactic.BVDecide.LRAT.Parser

open Thrackle Std.Sat Std.Tactic.BVDecide

/-- The checker gives every added clause the next free index, so the step numbers of the proof must be
consecutive after the `m` clauses of the formula.  `drat-trim` keeps only the lemmas it needs, with
gaps in the numbering; this pass closes the gaps.  It is not verified and need not be: the checker
then judges the renumbered proof. -/
def renumber (m : Nat) (proof : Array LRAT.IntAction) : Array LRAT.IntAction := Id.run do
  let mut map : Std.HashMap Nat Nat := {}
  let mut next := m + 1
  let mut out : Array LRAT.IntAction := Array.emptyWithCapacity proof.size
  for a in proof do
    let fix := fun (id : Nat) => if id ≤ m then id else map.getD id 0
    match a with
    | .addEmpty id hints =>
      out := out.push (.addEmpty next (hints.map fix))
      map := map.insert id next; next := next + 1
    | .addRup id c hints =>
      out := out.push (.addRup next c (hints.map fix))
      map := map.insert id next; next := next + 1
    | .addRat id c p hints rhints =>
      out := out.push (.addRat next c p (hints.map fix) (rhints.map fun (j, hs) => (fix j, hs.map fix)))
      map := map.insert id next; next := next + 1
    | .del ids => out := out.push (.del (ids.map fix))
  return out

def main (args : List String) : IO UInt32 := do
  match args with
  | "write" :: out :: ns =>
    for a in ns do
      let N := a.toNat!
      IO.FS.createDirAll s!"{out}/n{N}"
      for (name, G) in instances N do
        IO.FS.writeFile s!"{out}/n{N}/{name}.cnf" (formulaOf G).dimacs
        IO.println s!"n{N}/{name}"
    return 0
  | ["check", n, name, lratPath] =>
    match (instances n.toNat!).find? (fun p => p.1 == name) with
    | none => IO.eprintln s!"no case {name} with {n} vertices"; return 2
    | some (_, G) =>
      let t0 ← IO.monoMsNow
      let cnf := formulaOf G
      if !cnf.noZero then
        IO.eprintln "a literal of the formula is 0"; return 2
      let std := cnf.toStd
      let raw ← LRAT.loadLRATProof lratPath
      let proof := renumber cnf.clauses.size raw
      let t1 ← IO.monoMsNow
      let ok ← IO.lazyPure fun _ => LRAT.check proof std
      let t2 ← IO.monoMsNow
      IO.println s!"c n{n}/{name}: formula made here, {cnf.clauses.size} clauses, {cnf.nv} variables; proof: {proof.size} steps"
      IO.println s!"c formula and proof {t1 - t0} ms, check {t2 - t1} ms"
      if ok then
        IO.println "s VERIFIED (Std.Tactic.BVDecide.LRAT.check returned true for Thrackle.formulaOf)"; return 0
      else
        IO.println "s NOT VERIFIED"; return 1
  | _ =>
    IO.eprintln "usage: formula write OUTDIR N ...\n       formula check N NAME PROOF.lrat"
    return 2
