import SquareLinear

/-!
# Price algebra for an odd-cut lift

The cost of the heavy pair is `h i`. The light pair costs `l i`.
The mean capacity for parity correction is `j i`.
-/

namespace FundamentalMatch

open Finset

noncomputable section

/-- Affine interpolation to 1/2 increases each weighted sum to the specified value. -/
theorem increase_join {I R : Type} [Fintype R] (w : R → ℝ) (hw : ∑ r, w r = 1)
    (u : R → I → ℝ) (hu : ∀ r i, u r i ≤ 1/2)
    (j : I → ℝ) (hj : ∀ i, j i ≤ 1/2)
    (he : ∀ i, (∑ r, w r * u r i) ≤ j i) :
    ∃ v : R → I → ℝ, (∀ r i, u r i ≤ v r i) ∧ (∀ r i, v r i ≤ 1/2) ∧
      ∀ i, (∑ r, w r * v r i) = j i := by
  let s : I → ℝ := fun i => ∑ r, w r * u r i
  let t : I → ℝ := fun i => (j i - s i) / (1 / 2 - s i)
  have ht0 (i : I) : 0 ≤ t i := div_nonneg (sub_nonneg.mpr (he i)) (by linarith [he i, hj i])
  have ht1 (i : I) : t i ≤ 1 := by
    by_cases h : s i = 1 / 2
    · simp [t, h]
    · have hpos : 0 < 1 / 2 - s i := by
        have hle : s i ≤ 1 / 2 := (he i).trans (hj i)
        linarith [lt_of_le_of_ne hle h]
      exact (div_le_one hpos).mpr (by linarith [hj i])
  refine ⟨fun r i => (1 - t i) * u r i + t i * (1 / 2), ?_, ?_, ?_⟩
  · intro r i
    have h1 : 0 ≤ t i * (1 / 2 - u r i) := mul_nonneg (ht0 i) (sub_nonneg.mpr (hu r i))
    linarith
  · intro r i
    have h1 : 0 ≤ (1 - t i) * (1 / 2 - u r i) :=
      mul_nonneg (sub_nonneg.mpr (ht1 i)) (sub_nonneg.mpr (hu r i))
    linarith
  · intro i
    have hsum : ∑ r, w r * ((1 - t i) * u r i + t i * (1 / 2)) =
        (1 - t i) * s i + t i * (1 / 2) := by
      have hterm (r : R) : w r * ((1 - t i) * u r i + t i * (1 / 2)) =
          (1 - t i) * (w r * u r i) + (t i * (1 / 2)) * w r := by ring
      simp_rw [hterm, sum_add_distrib, ← mul_sum, hw, mul_one, s]
    rw [hsum]
    by_cases h : s i = 1 / 2
    · have hjh : j i = 1 / 2 := le_antisymm (hj i) (h ▸ he i)
      simp [t, h, hjh]
    · have hne : (1 / 2 - s i : ℝ) ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      have htm : t i * (1 / 2 - s i) = j i - s i := div_mul_cancel₀ _ hne
      linarith

#print axioms increase_join

end

/-- The lift sum is less than or equal to `4 * f a`. -/
theorem lift_price {I R : Type} [Fintype I] [DecidableEq I] [Fintype R]
    (p b : ℝ) (a h l j : I → ℝ) (hl : ∀ i, 0 ≤ l i)
    (heq : ∀ i, 4 * a i = p + b + j i)
    (w : R → ℝ) (hw : ∑ r, w r = 1)
    (T : R → Finset I) (u : R → I → ℝ)
    (ht : ∀ i, (∑ r, w r * if i ∈ T r then (1:ℝ) else 0) ≤ b)
    (hu : ∀ i, (∑ r, w r * u r i) = j i)
    (m : ℝ) :
    let f := fun x : I → ℝ => m + ∑ i, ((1 - x i) * h i + x i * l i)
    f (fun _ => p) + 2 * (∑ r, w r *
      (m + (1 - b/2) * (∑ i, h i) + (∑ i ∈ T r, l i)/2 + f (u r)/2)) ≤ 4 * f a := by
  intro f
  have hT : (∑ r, w r * ∑ i ∈ T r, l i) ≤ ∑ i, b * l i := by
    calc
      (∑ r, w r * ∑ i ∈ T r, l i)
        = ∑ r, ∑ i, (w r * if i ∈ T r then (1 : ℝ) else 0) * l i := by
          refine sum_congr rfl fun r _ => ?_
          rw [mul_sum]
          have hmem : (∑ i ∈ T r, w r * l i) =
              ∑ i, if i ∈ T r then w r * l i else 0 := by
            simp [sum_ite_mem]
          rw [hmem]
          refine sum_congr rfl fun i _ => ?_
          split_ifs <;> ring
      _ = ∑ i, (∑ r, w r * if i ∈ T r then (1 : ℝ) else 0) * l i := by
          rw [sum_comm]
          refine sum_congr rfl fun i _ => by rw [sum_mul]
      _ ≤ ∑ i, b * l i :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ht i) (hl i)
  have hfu : (∑ r, w r * f (u r)) = f j := by
    calc
      (∑ r, w r * f (u r))
        = ∑ r, (w r * m + ∑ i, w r * ((1 - u r i) * h i + u r i * l i)) := by
          refine sum_congr rfl fun r _ => ?_
          dsimp only [f]
          rw [mul_add, mul_sum]
      _ = (∑ r, w r) * m + ∑ i, ∑ r, w r * ((1 - u r i) * h i + u r i * l i) := by
          rw [sum_add_distrib, ← sum_mul, sum_comm]
      _ = f j := by
          rw [hw, one_mul]
          dsimp only [f]
          congr 1
          refine sum_congr rfl fun i _ => ?_
          calc
            (∑ r, w r * ((1 - u r i) * h i + u r i * l i))
              = (∑ r, w r) * h i - (∑ r, w r * u r i) * h i + (∑ r, w r * u r i) * l i := by
                simp_rw [sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
                refine sum_congr rfl fun r _ => by ring
            _ = (1 - j i) * h i + j i * l i := by
                rw [hw, hu i]
                ring
  have hsum :
      2 * (∑ r, w r * (m + (1 - b / 2) * (∑ i, h i) + (∑ i ∈ T r, l i) / 2 + f (u r) / 2)) =
        2 * m + (2 - b) * (∑ i, h i) + (∑ r, w r * ∑ i ∈ T r, l i) + ∑ r, w r * f (u r) := by
    have hsplit :
        ∀ r, w r * (m + (1 - b / 2) * (∑ i, h i) + (∑ i ∈ T r, l i) / 2 + f (u r) / 2) =
          w r * m + w r * ((1 - b / 2) * ∑ i, h i) +
            (w r * ∑ i ∈ T r, l i) / 2 + (w r * f (u r)) / 2 := fun r => by ring
    simp_rw [hsplit, sum_add_distrib, ← sum_mul, ← sum_div, hw, one_mul]
    ring
  rw [hsum, hfu]
  have hmain :
      f (fun _ => p) + (2 * m + (2 - b) * (∑ i, h i) + (∑ i, b * l i) + f j) = 4 * f a := by
    dsimp only [f]
    have htot :
        (∑ i, ((1 - p) * h i + p * l i)) + (2 - b) * (∑ i, h i) + (∑ i, b * l i) +
          (∑ i, ((1 - j i) * h i + j i * l i)) =
        4 * ∑ i, ((1 - a i) * h i + a i * l i) := by
      simp_rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      calc
        (1 - p) * h i + p * l i + (2 - b) * h i + b * l i + ((1 - j i) * h i + j i * l i)
          = (4 - (p + b + j i)) * h i + (p + b + j i) * l i := by ring
        _ = (4 - 4 * a i) * h i + (4 * a i) * l i := by rw [← heq i]
        _ = 4 * ((1 - a i) * h i + a i * l i) := by ring
    linarith
  linarith

#print axioms lift_price

end FundamentalMatch
