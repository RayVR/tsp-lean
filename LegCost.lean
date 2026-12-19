import RingData
import FractionalCuts
import Mathlib.Data.Fintype.BigOperators

/-!
# Objective sum for adjacent blocks

This file divides the Held-Karp LP objective on `Σ i, W i` into two sums.
Each block `W i` can have a different finite number of elements.
Only equal or adjacent indices can have positive weight.
The two terms count internal edges and forward edges.
-/

open scoped BigOperators

namespace TightChain

/-- Divide the Held-Karp LP objective into one internal sum and one forward sum
for adjacent blocks. -/
theorem leg_objective {n : ℕ} [NeZero n] {W : Fin n → Type}
    [∀ i, Fintype (W i)]
    {x : (Σ i, W i) → (Σ i, W i) → ℝ} (hn : 3 ≤ n) (hx : ∀ u v, x u v = x v u)
    (hs : ∀ i j (u : W i) (v : W j), i ≠ j → i + 1 ≠ j → j + 1 ≠ i → x ⟨i, u⟩ ⟨j, v⟩ = 0)
    {c : (Σ i, W i) → (Σ i, W i) → ℝ} (hc : ∀ a b, c a b = c b a) :
    FractionalCuts.objective c x =
      (∑ i, (1 / 2 : ℝ) * ∑ u : W i, ∑ v : W i, c ⟨i, u⟩ ⟨i, v⟩ * x ⟨i, u⟩ ⟨i, v⟩) +
        (∑ i, ∑ u : W i, ∑ w : W (i + 1), x ⟨i, u⟩ ⟨i + 1, w⟩ * c ⟨i, u⟩ ⟨i + 1, w⟩) := by
  let weight : Fin n → Fin n → ℝ := fun i j =>
    ∑ u : W i, ∑ v : W j, c ⟨i, u⟩ ⟨j, v⟩ * x ⟨i, u⟩ ⟨j, v⟩
  have htotal :
      (∑ a : Σ i, W i, ∑ b : Σ j, W j, c a b * x a b) =
        ∑ i : Fin n, ∑ j : Fin n, weight i j := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [Fintype.sum_sigma]
    exact Finset.sum_comm
  have hsymm : ∀ i j : Fin n, weight i j = weight j i := by
    intro i j
    dsimp only [weight]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    rw [hc ⟨i, u⟩ ⟨j, v⟩, hx ⟨i, u⟩ ⟨j, v⟩]
  have hzero : ∀ i j : Fin n, i ≠ j → i + 1 ≠ j → j + 1 ≠ i → weight i j = 0 := by
    intro i j h1 h2 h3
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
    rw [hs i j u v h1 h2 h3, mul_zero]
  have hsplit :
      (∑ i : Fin n, ∑ j : Fin n, weight i j) =
        (∑ i : Fin n, weight i i) +
          (∑ i : Fin n, weight i (i + 1)) +
          (∑ i : Fin n, weight i (i - 1)) := by
    have hinner : ∀ i : Fin n,
        (∑ j : Fin n, weight i j) = weight i i + weight i (i + 1) + weight i (i - 1) := by
      intro i
      exact PrismBarrier.fin_sum_three_neighbors hn i (weight i) (hzero i)
    simp_rw [hinner, Finset.sum_add_distrib]
  have hbwd :
      (∑ i : Fin n, weight i (i - 1)) = ∑ i : Fin n, weight i (i + 1) := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin n))]
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun i _ => hsymm (i + 1) i
  have hfwd :
      (∑ i : Fin n, weight i (i + 1)) =
        ∑ i : Fin n, ∑ u : W i, ∑ w : W (i + 1), x ⟨i, u⟩ ⟨i + 1, w⟩ * c ⟨i, u⟩ ⟨i + 1, w⟩ := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun w _ => mul_comm _ _
  unfold FractionalCuts.objective
  rw [htotal, hsplit, hbwd]
  have hhalf :
      (1 / 2 : ℝ) *
          ((∑ i : Fin n, weight i i) + (∑ i : Fin n, weight i (i + 1)) +
            (∑ i : Fin n, weight i (i + 1))) =
        ((1 / 2 : ℝ) * ∑ i : Fin n, weight i i) + ∑ i : Fin n, weight i (i + 1) := by
    ring
  rw [hhalf, Finset.mul_sum, hfwd]

#print axioms leg_objective

end TightChain
