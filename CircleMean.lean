import LinkedPrice
import SquarePairCost

/-!
# Weighted mean bound for `circlePrice`

The mean price uses individual estimates for the three edge classes.
-/

namespace FundamentalMatch

open Finset FractionalCuts

variable {I W F : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
    [DecidableEq F] {v : (I × Bool × Bool) ≃ W}
    {M H L : W → W} {pi : W → F}
    (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))
    (hw : ∀ i b d, L (v (i,b,d)) = v (i,!b,d))
include hv hw

/-- The weighted mean of `circlePrice` is not more than `4 / 3` of the objective of `squareTable`. -/
theorem circle_mean_price {R : Type} [Fintype R] (w : R → ℝ) (hw1 : ∑ s, w s = 1)
    (U : R → Finset F) (S T : R → Finset I) (D : R → Finset (I × Bool))
    (a : I → ℝ)
    (hγ : ∀ x, (∑ s, w s * if x ∈ U s then (1:ℝ) else 0) ≤ 2/3)
    (hheavy : ∀ i b, (∑ s, w s * ((if i ∉ S s ∧ (i,b) ∉ D s then (1:ℝ) else 0) +
      (if pi (v (i,b,false)) ∈ U s then (1:ℝ) else 0) / 2)) ≤ (4/3) * (1 - a i))
    (hlight : ∀ i, (∑ s, w s * ((if i ∈ S s then (1:ℝ) else 0) +
      (if i ∈ T s then (1:ℝ) else 0) / 2)) ≤ (4/3) * a i)
    (c : W → W → ℝ) (cs : ∀ p q, c p q = c q p) (cn : ∀ p q, 0 ≤ c p q) :
    (∑ s, w s * circlePrice pi v M (U s) (S s) (T s) (D s) c) ≤
      4 / 3 * objective c (squareTable v M H L a) := by
  have hswap {A : Type} [Fintype A] (f : R → A → ℝ) (g : A → ℝ) :
      (∑ s, w s * ∑ x, f s x * g x) = ∑ x, (∑ s, w s * f s x) * g x := by
    calc (∑ s, w s * ∑ x, f s x * g x)
        = ∑ s, ∑ x, w s * (f s x * g x) := sum_congr rfl fun s _ => mul_sum ..
      _ = ∑ x, ∑ s, w s * (f s x * g x) := Finset.sum_comm
      _ = ∑ x, (∑ s, w s * f s x) * g x :=
          sum_congr rfl fun x _ => by rw [sum_mul]; exact sum_congr rfl fun s _ => by ring
  have hM' :
      (∑ s, w s * ((∑ p, (1 + (if pi p ∈ U s then (1:ℝ) else 0) / 2) * c p (M p)) / 2)) ≤
        4 / 3 * ((∑ p, c p (M p)) / 2) := by
    have heq :
        (∑ s, w s * ((∑ p, (1 + (if pi p ∈ U s then (1:ℝ) else 0) / 2) * c p (M p)) / 2)) =
          (∑ p, (∑ s, w s * (1 + (if pi p ∈ U s then (1:ℝ) else 0) / 2)) * c p (M p)) / 2 := by
      simp only [← mul_div_assoc, ← sum_div]
      rw [hswap]
    rw [heq, ← mul_div_assoc, mul_sum]
    refine div_le_div_of_nonneg_right (sum_le_sum fun p _ => ?_) (by norm_num)
    refine mul_le_mul_of_nonneg_right ?_ (cn p (M p))
    have hwM : (∑ s, w s * (1 + (if pi p ∈ U s then (1:ℝ) else 0) / 2)) =
        (∑ s, w s) + (∑ s, w s * if pi p ∈ U s then (1:ℝ) else 0) / 2 := by
      rw [sum_div, ← sum_add_distrib]
      exact sum_congr rfl fun s _ => by ring
    linarith [hγ (pi p)]
  have hH' :
      (∑ s, w s * ∑ i, ∑ b, ((if i ∉ S s ∧ (i,b) ∉ D s then (1:ℝ) else 0) +
          (if pi (v (i,b,false)) ∈ U s then (1:ℝ) else 0) / 2) *
            c (v (i,b,false)) (v (i,b,true))) ≤
        4 / 3 * ∑ i, (1 - a i) * ∑ b, c (v (i,b,false)) (v (i,b,true)) := by
    have heq :
        (∑ s, w s * ∑ i, ∑ b, ((if i ∉ S s ∧ (i,b) ∉ D s then (1:ℝ) else 0) +
            (if pi (v (i,b,false)) ∈ U s then (1:ℝ) else 0) / 2) *
              c (v (i,b,false)) (v (i,b,true))) =
          ∑ i, ∑ b, (∑ s, w s * ((if i ∉ S s ∧ (i,b) ∉ D s then (1:ℝ) else 0) +
            (if pi (v (i,b,false)) ∈ U s then (1:ℝ) else 0) / 2)) *
              c (v (i,b,false)) (v (i,b,true)) := by
      simp_rw [← Fintype.sum_prod_type']
      exact hswap (fun s x => (if x.1 ∉ S s ∧ x ∉ D s then (1:ℝ) else 0) +
        (if pi (v (x.1,x.2,false)) ∈ U s then (1:ℝ) else 0) / 2)
        (fun x => c (v (x.1,x.2,false)) (v (x.1,x.2,true)))
    rw [heq, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_assoc, mul_sum]
    exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hheavy i b) (cn _ _)
  have hL' :
      (∑ s, w s * ∑ i, ((if i ∈ S s then (1:ℝ) else 0) + (if i ∈ T s then (1:ℝ) else 0) / 2) *
          ∑ b, c (v (i,false,b)) (v (i,true,b))) ≤
        4 / 3 * ∑ i, a i * ∑ b, c (v (i,false,b)) (v (i,true,b)) := by
    rw [hswap, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hlight i) (sum_nonneg fun b _ => cn _ _)
  rw [square_pair_cost v M H L hv hw a c cs, sum_add_distrib]
  have hsplit :
      (∑ s, w s * circlePrice pi v M (U s) (S s) (T s) (D s) c) =
        (∑ s, w s * ((∑ p, (1 + (if pi p ∈ U s then (1:ℝ) else 0) / 2) * c p (M p)) / 2)) +
        (∑ s, w s * ∑ i, ∑ b, ((if i ∉ S s ∧ (i,b) ∉ D s then (1:ℝ) else 0) +
          (if pi (v (i,b,false)) ∈ U s then (1:ℝ) else 0) / 2) *
            c (v (i,b,false)) (v (i,b,true))) +
        (∑ s, w s * ∑ i, ((if i ∈ S s then (1:ℝ) else 0) + (if i ∈ T s then (1:ℝ) else 0) / 2) *
          ∑ b, c (v (i,false,b)) (v (i,true,b))) := by
    simp only [circlePrice, sum_add_distrib, mul_add]
    ring
  linarith

#print axioms circle_mean_price

end FundamentalMatch
