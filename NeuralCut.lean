import ModelCut
import Mathlib.Data.List.MinMax

namespace ModelCut

/-- The hidden layer uses a row sum and the cost to vertex zero. -/
structure Weights where
  center : Int
  split : Int
  radius : Int
  shift : Int
  deriving Repr

variable {n w : ℕ} [NeZero n]

/-- The network uses the same three ReLU units at each vertex. -/
def propose (θ : Weights) (c : Fin n → Fin n → BitVec w) : Proposal n w :=
  let vs := List.finRange n
  let rows := Vector.ofFn fun i => (vs.map fun j => (c i j).toNat).sum
  let offset := rows.toList.sum / (2 * (n - 1))
  let level := Vector.ofFn fun i : Fin n => ((rows[i] : Int) - offset) / ((n - 2 : ℕ) : Int)
  let hidden := Vector.ofFn fun i : Fin n =>
    let u := ((c i 0).toNat : Int) - θ.center * (level[i] + level[(0 : Fin n)])
    (max 0 u, max 0 (-u), max 0 level[i])
  { side := fun i => decide (hidden[i].1 - hidden[i].2.1 > θ.split)
    outlier := fun i => decide (hidden[i].1 + hidden[i].2.1 ≤ θ.radius)
    potential := fun i => BitVec.ofNat w (hidden[i].2.2 + θ.shift).toNat }

/-- The loss penalizes small sides, outliers and violations of the cost margin. -/
def loss (c : Fin n → Fin n → BitVec w) (p : Proposal n w) : ℕ :=
  let vs := List.finRange n
  let clean := vs.filter fun i => !p.outlier i
  let small := [false, true].map fun s => 2 - clean.countP (fun i => p.side i == s)
  let hinge := clean.map fun i => (clean.map fun j =>
    if i < j then
      let a := (p.potential i).toNat + (p.potential j).toNat
      let b := (c i j).toNat
      if p.side i == p.side j then b + 6 - a else a + 6 - b
    else 0).sum
  100 * small.sum + 10 * (n - clean.length) + hinge.sum

/-- Minimize the loss on a finite grid of integer weights. The examples contain only costs. -/
def train (tables : List (Fin n → Fin n → BitVec w)) : Weights :=
  let grid : List Weights := do
    let center ← [0, 1, 2]
    let split ← [-8, 0, 8]
    let radius ← [-1, 2, 5]
    let shift ← [-4, -1, 0, 3]
    pure ⟨center, split, radius, shift⟩
  let scores := grid.map fun θ => ((tables.map fun c => loss c (propose θ c)).sum, θ)
  ((scores.argmin Prod.fst).getD (0, ⟨0, 0, 0, 0⟩)).2

end ModelCut
