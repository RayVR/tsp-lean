import CutInput
import Lean.Data.Json

open Lean CheckedWitness

namespace RoadCheck
variable {n : Nat}

/-- A negative value refutes positive semidefiniteness. -/
def quadratic (r : Fin n → Fin n → Int) (v : Fin n → Int) : Int :=
  ((List.finRange n).map fun i => v i *
    ((List.finRange n).map fun j => r i j * v j).sum).sum

def improves (c : Fin n → Fin n → Int) (a b x y : Fin n) : Bool :=
  decide (c a x + c b y < c a b + c x y ∧ c a y + c b x < c a b + c x y)

/-- Test the gains on the input table and the reflected table. -/
def star (c reflected : Fin n → Fin n → Int) (a b x : Fin n) : Bool :=
  decide (a ≠ b ∧ x ≠ a ∧ x ≠ b) &&
    (List.finRange n).all fun y =>
      y == a || y == b || y == x || (improves c a b x y && improves reflected a b x y)

structure Trial where
  p : Array Int
  d : Array Int
  direction : Array Int
  z : Array (Array Int)
  cuts : Array (Array Nat)
  stars : Array (Array Nat)
  deriving FromJson

structure Result where
  accepted : Array Bool
  potential : Array Bool
  excluded : Array Bool
  rayleigh : Int
  cutNs : Nat
  potentialNs : Nat
  starNs : Nat
  deriving ToJson

def run (matrix : Array (Array Nat)) (t : Trial) : IO Result := do
  let n := matrix.size
  if hn : n = 0 then throw (IO.userError "Empty table") else
  unless n ≥ 6 && matrix.all (·.size == n) && t.direction.size == n && t.p.size == n && t.d.size == n &&
      t.z.size == n && t.z.all (·.size == 8) &&
      t.cuts.all (eligible n) &&
      t.stars.all (fun s => s.size == 3 && s.all (· < n)) do
    throw (IO.userError "Invalid dimensions or proposal")
  let q := fun i j : Fin n => ((matrix[i.val]!)[j.val]! : Nat)
  unless decide (∀ i j, q i j = q j i) do throw (IO.userError "Asymmetric source")
  let start ← IO.monoNanosNow
  let accepted ← t.cuts.mapM fun s => do
    pure (direct q
      (fun i => s[i.val]! == 1) (fun i => s[i.val]! == 2))
  let mid ← IO.monoNanosNow
  let bias := 2^54
  let c := fun i j : Fin n => (matrix[i.val]!)[j.val]! * 1048576
  unless matrix.all (fun row => row.all (· < 2^30)) && t.p.all (fun v => v.natAbs < bias) do
    throw (IO.userError "Invalid width")
  let potential ← t.cuts.mapM fun s => do
    pure (ModelCut.verify (fun i j => BitVec.ofNat 64 (c i j + 2*bias))
      ⟨fun i => s[i.val]! == 1, fun i => s[i.val]! == 2,
        fun i => BitVec.ofNat 64 (t.p[i.val]! + (bias : Int)).toNat⟩)
  let next ← IO.monoNanosNow
  let gram := Vector.ofFn fun i : Fin n => Vector.ofFn fun j : Fin n =>
    ((List.range 8).map fun k => (t.z[i.val]!)[k]! * (t.z[j.val]!)[k]!).sum
  let excluded ← t.stars.mapM fun s => do
    let ix := fun k : Nat => (⟨s[k]! % n, Nat.mod_lt _ (by omega)⟩ : Fin n)
    pure (star (fun i j => (matrix[i.val]!)[j.val]!) (fun i j => -4 * gram[i][j] - (c i j : Int))
      (ix 0) (ix 1) (ix 2))
  let stop ← IO.monoNanosNow
  let r := fun i j : Fin n => t.p[i.val]! + t.p[j.val]! - (c i j : Int) +
    (if i == j then 2 * t.d[i.val]! else 0) -
    2 * gram[i][j]
  let value := quadratic r (fun i => t.direction[i.val]!)
  return ⟨accepted, potential, excluded, value, mid-start, next-mid, stop-next⟩

end RoadCheck

def main (args : List String) : IO Unit := do
  let [tables, proposals] := args | throw (IO.userError "Supply two JSON files")
  let matrices : Array (Array (Array Nat)) ← IO.ofExcept
    (Json.parse (← IO.FS.readFile tables) >>= fromJson?)
  let trials : Array RoadCheck.Trial ← IO.ofExcept
    (Json.parse (← IO.FS.readFile proposals) >>= fromJson?)
  unless matrices.size == trials.size do throw (IO.userError "Different batch sizes")
  for c in matrices, t in trials do
    IO.println (toJson (← RoadCheck.run c t)).compress
    (← IO.getStdout).flush
