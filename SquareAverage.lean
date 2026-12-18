import SquareWalk

/-!
# Average cost of eight tours for each matching

A mark is in the matching with probability one third.
The average edge counts before shortcuts are four thirds on each rail
and two thirds on each cap edge.
-/

namespace RailBridge

open Finset

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]

theorem square_average (w : K → ℝ) (D : K → Finset I) (hw : ∑ k, w k = 1)
    (hd : ∀ p : I × Bool, (∑ k, w k * (if p.1 ∈ D k then 1 else 0)) = 1 / 3)
    (r a b : I × Bool → ℝ) :
    (∑ k, w k * ∑ p : I × Bool, if p.1 ∈ D k then 16 * r p + 4 * a p + 8 * b p
      else 8 * r p + 6 * a p + 4 * b p) =
    8 * (4 / 3 * ((∑ p, r p) + (∑ p, (a p + b p)) / 2)) := by
  simp only [mul_sum]
  rw [sum_comm, sum_div, ← sum_add_distrib, mul_sum, mul_sum]
  apply sum_congr rfl
  intro p _
  let A := 8 * r p + 6 * a p + 4 * b p
  let B := 8 * r p - 2 * a p + 4 * b p
  have he (k : K) :
      w k * (if p.1 ∈ D k then 16 * r p + 4 * a p + 8 * b p
        else 8 * r p + 6 * a p + 4 * b p) =
      w k * A + w k * (if p.1 ∈ D k then 1 else 0) * B := by
    dsimp [A, B]
    split <;> ring
  simp_rw [he]
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, hw, hd]
  dsimp [A, B]
  ring

#print axioms square_average

end RailBridge
