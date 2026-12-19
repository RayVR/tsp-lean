import LiftPrice

/-!
# Price algebra for the switch and odd-lift combination

The cost of the heavy pair is `h i`. The cost of the light pair is `l i`.
The mean capacity for parity correction is `j i`.
-/

namespace FundamentalMatch

open Finset

/-- The weighted combination of the switch tour and the odd-lift tour is less than or equal to
`4 * (K + ε) * f a`. -/
theorem cyclic_price {I : Type} [Fintype I] (K ε p : ℝ) (hk : 0 < K) (he : 0 ≤ ε)
    (a h l j : I → ℝ) (heq : ∀ i, 4 * (K + ε) * a i = (K + 3 * ε) * p + (2 + ε) + K * j i)
    (m : ℝ) (hm : 0 ≤ m) :
    let f := fun x : I → ℝ => m + ∑ i, ((1 - x i) * h i + x i * l i)
    (K + 3 * ε) * f (fun _ => p) + 2 * K *
        (m + (1 - 1/K) * (∑ i, h i) + (2 + ε)/K * (∑ i, l i)/2 + f j/2) ≤
      4 * (K + ε) * f a := by
  intro f
  have hK : K ≠ 0 := hk.ne'
  have hsum :
      (K + 3 * ε) * (∑ i, ((1 - p) * h i + p * l i)) +
        (2 * K - 2) * (∑ i, h i) + (2 + ε) * (∑ i, l i) +
        K * (∑ i, ((1 - j i) * h i + j i * l i)) =
      4 * (K + ε) * (∑ i, ((1 - a i) * h i + a i * l i)) := by
    simp_rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    calc
      (K + 3 * ε) * ((1 - p) * h i + p * l i) + (2 * K - 2) * h i + (2 + ε) * l i +
          K * ((1 - j i) * h i + j i * l i)
        = (4 * (K + ε) - ((K + 3 * ε) * p + (2 + ε) + K * j i)) * h i +
            ((K + 3 * ε) * p + (2 + ε) + K * j i) * l i := by ring
      _ = (4 * (K + ε) - 4 * (K + ε) * a i) * h i + (4 * (K + ε) * a i) * l i := by
          rw [← heq i]
      _ = 4 * (K + ε) * ((1 - a i) * h i + a i * l i) := by ring
  have hmul :
      (K + 3 * ε) * f (fun _ => p) +
        2 * K * (m + (1 - 1 / K) * (∑ i, h i) + (2 + ε) / K * (∑ i, l i) / 2 + f j / 2) =
      (4 * K + 3 * ε) * m +
        ((K + 3 * ε) * (∑ i, ((1 - p) * h i + p * l i)) +
          (2 * K - 2) * (∑ i, h i) + (2 + ε) * (∑ i, l i) +
          K * (∑ i, ((1 - j i) * h i + j i * l i))) := by
    dsimp only [f]
    field_simp [hK]
    ring
  have hslack :
      (K + 3 * ε) * f (fun _ => p) +
        2 * K * (m + (1 - 1 / K) * (∑ i, h i) + (2 + ε) / K * (∑ i, l i) / 2 + f j / 2) +
        ε * m =
      4 * (K + ε) * f a := by
    rw [hmul, hsum]
    dsimp only [f]
    ring
  linarith [mul_nonneg he hm]

#print axioms cyclic_price

/-- The lower and upper bounds on `a` give a mean capacity `j` between `0` and `1/2`. -/
theorem cyclic_prices {I : Type} (K ε p : ℝ) (hk : 0 < K) (a : I → ℝ)
    (ha : ∀ i, (K + 3 * ε) * p + (2 + ε) ≤ 4 * (K + ε) * a i)
    (hu : ∀ i, 4 * (K + ε) * a i ≤ (K + 3 * ε) * p + (2 + ε) + K / 2) :
    ∃ j : I → ℝ, (∀ i, 0 ≤ j i) ∧ (∀ i, j i ≤ 1/2) ∧
      ∀ i, 4 * (K + ε) * a i = (K + 3 * ε) * p + (2 + ε) + K * j i := by
  refine ⟨fun i => (4 * (K + ε) * a i - ((K + 3 * ε) * p + (2 + ε))) / K, ?_, ?_, ?_⟩
  · intro i
    exact div_nonneg (sub_nonneg.mpr (ha i)) hk.le
  · intro i
    exact (div_le_iff₀ hk).mpr (by linarith [hu i])
  · intro i
    rw [mul_div_cancel₀ _ hk.ne']
    ring

#print axioms cyclic_prices

end FundamentalMatch
