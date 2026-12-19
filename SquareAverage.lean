import PairBits

/-!
# Average cost of eight tours for each matching

A compressed edge is in the matching with probability one third.
The bounds give an average of four thirds on each rail and two thirds on each cap edge.
This includes the pairs of parallel rails in a chain.
-/

namespace RailBridge

open Finset

noncomputable section

variable {V B K : Type} [Fintype V] [DecidableEq V] [DecidableEq B] [Fintype K]

def squareFee (inside matched : Bool) (r a b : ℝ) : ℝ :=
  if inside then
    if matched then 8 * r + 8 * b else 12 * r + 8 * a + 4 * b
  else if matched then 16 * r + 4 * a + 8 * b else 8 * r + 6 * a + 4 * b

theorem square_average (A : Equiv.Perm (V × Bool)) (j : V × Bool → B × Bool)
    (w : K → ℝ) (D : K → Finset B) (hw : ∑ k, w k = 1)
    (hd : ∀ p : B × Bool, (∑ k, w k * (if p.1 ∈ D k then 1 else 0)) = 1 / 3)
    (r a b : V × Bool → ℝ) :
    (∑ k, w k * ∑ p, squareFee (decide (A (A p) = p)) (decide ((j p).1 ∈ D k))
      (r p) (a p) (b p)) =
    8 * (4 / 3 * ((∑ p, r p) + (∑ p, (a p + b p)) / 2)) := by
  simp only [mul_sum]
  rw [sum_comm, sum_div, ← sum_add_distrib, mul_sum, mul_sum]
  apply sum_congr rfl
  intro p _
  let fee := fun m => squareFee (decide (A (A p) = p)) m (r p) (a p) (b p)
  have he (k : K) : w k * fee (decide ((j p).1 ∈ D k)) =
      w k * fee false + w k * (if (j p).1 ∈ D k then 1 else 0) * (fee true - fee false) := by
    by_cases hm : (j p).1 ∈ D k <;> simp [hm]
    ring
  change (∑ k, w k * fee (decide ((j p).1 ∈ D k))) = _
  simp_rw [he]
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, hw, hd]
  by_cases h : A (A p) = p <;> simp [fee, squareFee, h] <;> ring

#print axioms square_average

end
end RailBridge
