import StarCeiling
import CheckedWitness
import Lean.Data.Json

open Lean CheckedWitness StarCeiling

structure Table where
  name : String
  cost : Array (Array Int)
  deriving FromJson

structure Proposal where
  name : String
  right : Array Nat
  dirty : Array Nat
  scale : Nat
  potential : Array Int
  low : Int
  high : Int
  cross : Int
  stars : Array (Array Nat)
  deriving FromJson

private def checkStar {n : Nat} (cost : Fin n → Fin n → ℤ) (s : Array Nat) : Bool :=
  match s.toList with
  | [a,b,x] =>
    if h : a < n ∧ b < n ∧ x < n then
      a < b && x != a && x != b && integerTest cost ⟨a,h.1⟩ ⟨b,h.2.1⟩ ⟨x,h.2.2⟩
    else false
  | _ => false

def replay (source : Table) (p : Proposal) : Bool := Id.run do
  let n := source.cost.size
  unless source.name == p.name && n ≥ 6 && source.cost.all (·.size == n) &&
      p.scale > 0 && p.potential.size == n &&
      p.right.all (· < n) && p.dirty.all (· < n) &&
      p.dirty.toList.Nodup && p.right.toList.Nodup &&
      p.dirty.all (fun v => !p.right.contains v) do return false
  let cost (i j : Fin n) : Int := (source.cost[i.val]!)[j.val]!
  let w : CutWitness n := {
    cost := fun i j => (cost i j : ℚ)
    cut := fun i => p.right.contains i.val
    dirty := fun i => p.dirty.contains i.val
    potential := some fun i => (p.potential[i.val]! : ℚ) / p.scale
    residual := some ⟨(p.low : ℚ) / p.scale, (p.high : ℚ) / p.scale, (p.cross : ℚ) / p.scale⟩
  }
  return (cleanSide w.cut w.dirty false).length ≥ 3 &&
    (cleanSide w.cut w.dirty true).length ≥ 3 && checkResidual w &&
    p.stars.all (checkStar cost)

private def readArray {α : Type} [FromJson α] (path : String) : IO (Array α) := do
  let text ← IO.FS.readFile path
  IO.ofExcept (Json.parse text >>= fromJson?)

def main (args : List String) : IO Unit := do
  let [input,certs] := args | throw (IO.userError "Supply separate cost and witness files.")
  let tables : Array Table ← readArray input
  let proposals : Array Proposal ← readArray certs
  unless tables.size > 0 && tables.size == proposals.size do
    throw (IO.userError "Inconsistent table and certificate counts.")
  for t in tables, p in proposals do
    unless replay t p do throw (IO.userError s!"Rejected the certificate for {t.name}.")
    IO.println s!"{t.name}  dirty {p.dirty.size}  stars {p.stars.size}"
