import CutInput
import Lean.Data.Json

open Lean RoadCheck

structure Batch where
  cuts : Array (Array Nat)
  deriving FromJson

/-- Stop at the first cut with three clean cities on each side and at most three outliers. -/
def main (args : List String) : IO Unit := do
  let [tables, proposals] := args | throw (IO.userError "Supply two JSON files")
  let matrices : Array (Array (Array Nat)) ← IO.ofExcept
    (Json.parse (← IO.FS.readFile tables) >>= fromJson?)
  let trials : Array Batch ← IO.ofExcept
    (Json.parse (← IO.FS.readFile proposals) >>= fromJson?)
  unless matrices.size == trials.size do throw (IO.userError "Different batch sizes")
  for matrix in matrices, t in trials do
    let n := matrix.size
    unless n ≥ 6 && matrix.all (·.size == n) do throw (IO.userError "Invalid table")
    let q := fun i j : Fin n => (matrix[i.val]!)[j.val]!
    let start ← IO.monoNanosNow
    let ix := t.cuts.findIdx? fun s =>
      eligible n s && direct q (fun i => s[i.val]! == 1) (fun i => s[i.val]! == 2)
    let stop ← IO.monoNanosNow
    IO.println (toJson (ix, stop - start)).compress
