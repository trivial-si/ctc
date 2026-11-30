/-
Check an LRAT refutation of a DIMACS formula with the LRAT checker of Lean's standard library.

The checker `Std.Tactic.BVDecide.LRAT.check` comes with the theorem
`Std.Tactic.BVDecide.LRAT.check_sound : check proof cnf → cnf.Unsat`, restated below as `unsat_of_accept`.
What is not verified here: the DIMACS parser `parseDimacs` (about forty lines) and the Lean compiler
that turns `check` into machine code.  The proof file itself needs no trust: it is only a hint for the checker.

usage: lratcheck FILE.cnf FILE.lrat
-/
import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser
import Std.Data.HashMap

open Std.Sat
open Std.Tactic.BVDecide

/-- If the verified checker accepts, the formula has no satisfying assignment. -/
theorem unsat_of_accept (proof : Array LRAT.IntAction) (cnf : CNF Nat)
    (h : LRAT.check proof cnf = true) : cnf.Unsat :=
  LRAT.check_sound proof cnf h

structure Dimacs where
  cnf : CNF Nat
  maxVar : Nat
  declaredVars : Nat
  declaredClauses : Nat

@[inline] def isDigit (c : UInt8) : Bool := c ≥ 48 && c ≤ 57

/-- DIMACS parser on bytes.  Variable `d` of the file becomes variable `d - 1`; the literal `-d`
becomes `(d - 1, false)`.  Clauses keep the order of the file, so clause number `k` of the file is
clause `k` of the LRAT numbering. -/
def parseDimacs (b : ByteArray) : Except String Dimacs := Id.run do
  let n := b.size
  let mut i := 0
  let mut clauses : Array (CNF.Clause Nat) := #[]
  let mut cur : CNF.Clause Nat := []
  let mut maxVar := 0
  let mut header : Array Nat := #[]
  let mut lineStart := true
  while i < n do
    let c := b[i]!
    if lineStart && (c == 99 || c == 112) then          -- a line starting with 'c' or 'p'
      let isHeader := c == 112
      let mut v := 0
      let mut inNum := false
      while i < n && b[i]! != 10 do
        let d := b[i]!
        if isHeader then
          if isDigit d then
            v := v * 10 + (d - 48).toNat; inNum := true
          else if inNum then
            header := header.push v; v := 0; inNum := false
        i := i + 1
      if isHeader && inNum then header := header.push v
    else if c == 10 then
      lineStart := true; i := i + 1
    else if c == 32 || c == 9 || c == 13 then
      i := i + 1
    else
      lineStart := false
      let neg := c == 45
      if neg then i := i + 1
      let mut v := 0
      let mut digits := 0
      while i < n && isDigit b[i]! do
        v := v * 10 + (b[i]! - 48).toNat; i := i + 1; digits := digits + 1
      if digits == 0 then return .error s!"unexpected byte {c} at offset {i}"
      if v == 0 then
        if neg then return .error s!"'-0' at offset {i}"
        clauses := clauses.push cur; cur := []
      else
        cur := (v - 1, !neg) :: cur
        if v > maxVar then maxVar := v
  if !cur.isEmpty then return .error "the last clause is not terminated by 0"
  if header.size != 2 then return .error "missing or malformed 'p cnf' line"
  return .ok { cnf := { clauses := clauses }, maxVar := maxVar, declaredVars := header[0]!, declaredClauses := header[1]! }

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
  | [cnfPath, lratPath] =>
    let t0 ← IO.monoMsNow
    let bytes ← IO.FS.readBinFile cnfPath
    match parseDimacs bytes with
    | .error e => IO.eprintln s!"DIMACS error: {e}"; return 2
    | .ok d =>
      if d.cnf.clauses.size != d.declaredClauses then
        IO.eprintln s!"DIMACS error: {d.cnf.clauses.size} clauses read, {d.declaredClauses} declared"; return 2
      if d.maxVar > d.declaredVars then
        IO.eprintln s!"DIMACS error: variable {d.maxVar} used, {d.declaredVars} declared"; return 2
      let raw ← LRAT.loadLRATProof lratPath
      let proof := renumber d.cnf.clauses.size raw
      let t1 ← IO.monoMsNow
      let ok ← IO.lazyPure fun _ => LRAT.check proof d.cnf
      let t2 ← IO.monoMsNow
      IO.println s!"c formula: {d.cnf.clauses.size} clauses, {d.maxVar} variables; proof: {proof.size} steps"
      IO.println s!"c read and renumber {t1 - t0} ms, check {t2 - t1} ms"
      if ok then
        IO.println "s VERIFIED (Std.Tactic.BVDecide.LRAT.check returned true)"; return 0
      else
        IO.println "s NOT VERIFIED"; return 1
  | _ => IO.eprintln "usage: lratcheck FILE.cnf FILE.lrat"; return 2
