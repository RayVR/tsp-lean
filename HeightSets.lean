import PathSpacing

namespace FractionalCuts
open Finset CutObjectives
open scoped Classical
noncomputable section

/-- The vertices at or below height t. -/
def heightSet {V : Type*} [Fintype V] (z : V → ℝ) (t : ℝ) : Finset V :=
  univ.filter fun v => z v ≤ t

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Steps of a column where no internal edge crosses the height cut. -/
def gapSteps (x : V → V → ℝ) (z : V → ℝ) (A : Finset V) (p : ℕ) : Finset (Fin p) :=
  univ.filter fun j => objective (internalAcross (heightSet z ((j.val : ℝ) / p)) A) x = 0

/-- One indicator for each step in a set of missing steps. -/
def gapWeight (p : ℕ) (M : Finset (Fin p)) (t : ℝ) : ℝ :=
  ∑ j ∈ M, if (j.val : ℝ) / p ≤ t ∧ t < ((j.val : ℝ) + 1) / p then 1 else 0

end
end FractionalCuts
