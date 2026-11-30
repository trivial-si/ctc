/-
streamcheck N NAME PROOF
    checks a proof for the formula of the case NAME with N vertices, like `formula check`, but takes
    the proof one step at a time and forgets each step after it is done.  PROOF is a file in the
    LRAT format, binary or text, or `-` for the standard input, so that a solver can write its proof
    into a pipe that this program reads.  The memory needed is that of the clauses that are in use
    at one moment, not that of the whole proof.

    The formula is built inside the program (`Thrackle.formulaOf`); no formula file is read.  Every
    step is performed by `Thrackle.Stream.State.step`, that is, by the functions of the LRAT checker
    of Lean's standard library.  The answer "s VERIFIED" is printed only when a step returned
    `Outcome.unsat`, which carries a proof that the formula has no solution; by the theorem
    `Thrackle.no_pattern_of_steps` this means: no abstract pattern on that graph with that rotation
    system satisfies (K) and (T).

    Reading, parsing and renumbering are not verified and need not be: whatever steps they produce,
    a wrong step is rejected by the checker.

streamcheck N NAME PROOF api
    the same for a proof of a solver that got the formula through its programming interface and
    not from a file; such a solver numbers the clauses differently (see `Numbering`).
-/
import ThrackleFormula.Stream
import Std.Tactic.BVDecide.LRAT.Parser

open Thrackle Std.Sat Std.Tactic.BVDecide

/-- A proof file that is read piece by piece. -/
structure Reader where
  stream : IO.FS.Stream
  buf : ByteArray := ByteArray.empty
  pos : Nat := 0            -- the next unread byte of `buf`
  eof : Bool := false
  text : Bool := false      -- the text format (decided at the first byte)
  started : Bool := false
  bytes : Nat := 0          -- bytes read from the stream so far

namespace Reader

/-- Reads the next piece; the unread rest of the buffer is kept in front of it. -/
def refill (r : Reader) : IO Reader := do
  if r.eof then return r
  let piece ← r.stream.read (1048576 : USize)
  if piece.isEmpty then return { r with eof := true }
  let rest := r.buf.extract r.pos r.buf.size
  return { r with buf := rest ++ piece, pos := 0, bytes := r.bytes + piece.size }

/-- In the text format: skips line ends, blanks and comment lines.  `none` when a comment line is
not complete in the buffer. -/
partial def skipBlank (buf : ByteArray) (pos : Nat) : Option Nat :=
  if h : pos < buf.size then
    let b := buf[pos]
    if b == 10 || b == 13 || b == 32 then skipBlank buf (pos + 1)
    else if b == 99 then                     -- 'c': a comment, up to the end of the line
      let rec lineEnd (p : Nat) : Option Nat :=
        if h : p < buf.size then (if buf[p] == 10 then some (p + 1) else lineEnd (p + 1)) else none
      match lineEnd pos with
      | some p => skipBlank buf p
      | none => none
    else some pos
  else some pos

/-- The next step of the proof, or `none` at its end. -/
partial def next (r : Reader) : IO (Option LRAT.IntAction × Reader) := do
  let mut r := r
  if !r.eof && r.buf.size - r.pos < 65536 then r ← r.refill
  if !r.started && r.pos < r.buf.size then
    let b := r.buf[r.pos]!
    r := { r with started := true, text := !(b == 97 || b == 100) }      -- binary steps begin with 'a' or 'd'
  if r.text then
    match skipBlank r.buf r.pos with
    | some p => r := { r with pos := p }
    | none =>
      if r.eof then return (none, r) else return ← (← r.refill).next
  if r.pos ≥ r.buf.size then
    if r.eof then return (none, r) else return ← (← r.refill).next
  let it : ByteArray.Iterator := ⟨r.buf, r.pos⟩
  let res := if r.text then LRAT.Parser.Text.parseAction it else LRAT.Parser.Binary.parseAction it
  match res with
  | .success it' a => return (some a, { r with pos := it'.idx })
  | .error _ e =>
    if r.eof then
      throw <| IO.userError s!"the proof cannot be read near byte {r.bytes - (r.buf.size - r.pos)}: {e}"
    else
      (← r.refill).next          -- the step was not complete in the buffer: read on and try again

/-- Reads the stream to its end, so that a program writing into a pipe is not cut off. -/
partial def drain (r : Reader) : IO Unit := do
  if r.eof then return
  let piece ← r.stream.read (1048576 : USize)
  if piece.isEmpty then return
  drain r

end Reader

/-- How a check ended. -/
inductive Verdict (goal : Prop) where
  | verified (h : goal)
  | notVerified (why : String)

structure Counts where
  added : Nat := 0
  deleted : Nat := 0
  live : Nat := 0           -- entries of the renumbering table now
  maxLive : Nat := 0

/-- How the numbers that the proof gives to clauses are understood.

`file`: the solver read the formula from a file.  Then the clauses of the formula have the numbers
1 to `m`, in the order of the file, and the clauses of the proof have larger numbers.

`api`: the formula was handed to the solver clause by clause through its programming interface
(as PySAT does).  Then the solver numbers the clauses of the formula and the clauses it derives in
one row, as they come, and a clause that it derives while the formula is still being handed over
gets a number between those of the formula.  The clauses of the formula are then exactly the
numbers that no step of the proof has added, in increasing order (`advance`). -/
inductive Numbering where
  | file
  | api
deriving BEq

/-- `api` numbering: the numbers `last + 1 .. upTo` have not been added by any step, so they are the
next clauses of the formula, as long as there are any (`nextOrig ≤ m`). -/
def advance (m : Nat) (table : Std.HashMap Nat Nat) (last nextOrig upTo : Nat) :
    Std.HashMap Nat Nat × Nat := Id.run do
  let mut table := table
  let mut k := nextOrig
  for id in [last + 1 : upTo + 1] do
    if k ≤ m then
      table := table.insert id k
      k := k + 1
  return (table, k)

/-- The index, in the checker, of the clause with the number `id`; 0, where the checker holds no
clause, for a number that is not known. -/
@[inline] def fixId (nb : Numbering) (m : Nat) (table : Std.HashMap Nat Nat) (id : Nat) : Nat :=
  if nb == .file && id ≤ m then id else table.getD id 0

def fixIds (nb : Numbering) (m : Nat) (table : Std.HashMap Nat Nat) (ids : Array Nat) : Array Nat := Id.run do
  let mut out : Array Nat := Array.emptyWithCapacity ids.size
  for id in ids do out := out.push (fixId nb m table id)
  return out

/-- The indices, in the checker, of the clauses that a deletion step names; numbers that are not
known are left out. -/
def delIndices (nb : Numbering) (m : Nat) (table : Std.HashMap Nat Nat) (ids : Array Nat) : Array Nat := Id.run do
  let mut out : Array Nat := Array.emptyWithCapacity ids.size
  for id in ids do
    let i := fixId nb m table id
    if i != 0 then out := out.push i
  return out

/-- The loop.  `m` is the number of clauses of the formula.  The checker of the library gives every
added clause the next free index (`nextIdx`), whatever number the proof gives it, so the numbers of
the proof are translated with a table.  A number that the table does not know becomes 0, where the
checker holds no clause, so a step that needs it is rejected.  `last` and `nextOrig` are used with
the `api` numbering only: the largest number met so far, and the clause of the formula that the next
free number names. -/
partial def loop {n : Nat} {goal : Prop} (s : Stream.State n goal) (r : Reader) (nb : Numbering)
    (m nextIdx last nextOrig : Nat) (table : Std.HashMap Nat Nat) (cnt : Counts) :
    IO (Verdict goal × Reader × Counts) := do
  let (a?, r) ← r.next
  match a? with
  | none => return (.notVerified "the proof ends before the empty clause is derived", r, cnt)
  | some a =>
    -- the largest number that this step may name without having added it
    let reach := match a with
      | .addEmpty id _ => id - 1
      | .addRup id _ _ => id - 1
      | .addRat id _ _ _ _ => id - 1
      | .del ids => ids.foldl max 0
    let (table, nextOrig) :=
      if nb == .api && reach > last then advance m table last nextOrig reach else (table, nextOrig)
    let last := match a with
      | .del _ => max last reach
      | _ => max last (reach + 1)
    match a with
    | .addEmpty id hints =>
      match s.step (.addEmpty id (fixIds nb m table hints)) with
      | .unsat h => return (.verified h, r, cnt)
      | _ => return (.notVerified s!"step {id}, which adds the empty clause, was rejected", r, cnt)
    | .addRup id c hints =>
      match s.step (.addRup id c (fixIds nb m table hints)) with
      | .next s' =>
        let live := cnt.live + 1
        loop s' r nb m (nextIdx + 1) last nextOrig (table.insert id nextIdx)
          { cnt with added := cnt.added + 1, live := live, maxLive := max cnt.maxLive live }
      | .unsat h => return (.verified h, r, cnt)
      | .rejected => return (.notVerified s!"step {id} was rejected", r, cnt)
    | .addRat id c p hints ratHints =>
      let ratHints' := ratHints.map fun (j, hs) => (fixId nb m table j, fixIds nb m table hs)
      match s.step (.addRat id c p (fixIds nb m table hints) ratHints') with
      | .next s' =>
        let live := cnt.live + 1
        loop s' r nb m (nextIdx + 1) last nextOrig (table.insert id nextIdx)
          { cnt with added := cnt.added + 1, live := live, maxLive := max cnt.maxLive live }
      | .unsat h => return (.verified h, r, cnt)
      | .rejected => return (.notVerified s!"step {id} was rejected", r, cnt)
    | .del ids =>
      -- first everything that reads the table, then the removal: a table that is still needed
      -- afterwards would be copied as a whole by the first removal
      let idx := delIndices nb m table ids
      let gone := ids.foldl (fun k id => if table.getD id 0 > m then k + 1 else k) 0      -- added clauses among them
      let table' := ids.foldl (fun t id => if nb == .file && id ≤ m then t else t.erase id) table
      match s.step (.del idx) with
      | .next s' =>
        loop s' r nb m nextIdx last nextOrig table'
          { cnt with deleted := cnt.deleted + idx.size, live := cnt.live - gone }
      | .unsat h => return (.verified h, r, cnt)
      | .rejected => return (.notVerified "a deletion step was rejected", r, cnt)

def check (n name path : String) (nb : Numbering) : IO UInt32 := do
  match (instances n.toNat!).find? (fun p => p.1 == name) with
  | none => IO.eprintln s!"no case {name} with {n} vertices"; return 2
  | some (_, G) =>
    let t0 ← IO.monoMsNow
    let cnf := formulaOf G
    if !cnf.noZero then
      IO.eprintln "a literal of the formula is 0"; return 2
    let std := cnf.toStd
    let m := cnf.clauses.size
    let s := Stream.State.init std
    let stream ← if path == "-" then IO.getStdin
                 else IO.FS.Stream.ofHandle <$> IO.FS.Handle.mk path .read
    let t1 ← IO.monoMsNow
    let (verdict, r, cnt) ← loop s { stream := stream } nb m (m + 1) 0 1 {} {}
    let t2 ← IO.monoMsNow
    -- after a success the rest of the input is read, so that a solver writing into a pipe ends
    -- in peace; after a failure the program stops at once, which also stops the writer
    if let .verified _ := verdict then r.drain
    IO.println s!"c n{n}/{name}: formula made here, {m} clauses, {cnf.nv} variables"
    IO.println s!"c proof read step by step: {cnt.added} clauses added, {cnt.deleted} deleted, at most {cnt.maxLive} added clauses in use at one time, {r.bytes} bytes read"
    IO.println s!"c formula {t1 - t0} ms, proof {t2 - t1} ms"
    match verdict with
    | .verified _ =>
      IO.println "s VERIFIED (every step accepted by Thrackle.Stream.State.step, empty clause derived for Thrackle.formulaOf)"
      return 0
    | .notVerified why =>
      IO.println s!"c {why}"
      IO.println "s NOT VERIFIED"
      return 1

def main (args : List String) : IO UInt32 := do
  match args with
  | [n, name, path] => check n name path .file
  | [n, name, path, "api"] => check n name path .api
  | _ =>
    IO.eprintln "usage: streamcheck N NAME PROOF.lrat [api]     (PROOF.lrat may be - for the standard input)"
    return 2
