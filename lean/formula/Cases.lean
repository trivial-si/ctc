/-
cases N ...
    prints the cases with N vertices as they are defined in ThrackleFormula/Graphs.lean, one per line:
    NAME | number of vertices | directed edges | rotation system.
    tests/graphs_check.py compares this list with the list of thrackle/graphs.py and with an
    enumeration of the graphs that does not use the classification of Lemma 3.1.
-/
import ThrackleFormula.Graphs

open Thrackle

def main (args : List String) : IO UInt32 := do
  for a in args do
    for (name, G) in instances a.toNat! do
      IO.println s!"{name} | {G.n} | {G.edges.toList} | {G.rot}"
  return 0
