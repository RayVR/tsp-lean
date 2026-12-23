import QuarticWalkCost

/-!
# Endpoint price bounds

The degree limits at many vertices give one bound for all endpoint prices.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

theorem sum_endpoint_prices (hl : ∀ e, (g e).1 ≠ (g e).2)
    (A : Finset E) (p : V → ℝ) :
    (∑ e ∈ A, (p (g e).1 + p (g e).2)) =
      ∑ v, ((A ∩ star g v).card : ℝ) * p v := by
  have h := price_visits hl (fun e => if e ∈ A then 1 else 0) p
  simpa only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul,
    ← sum_filter, filter_mem_eq_inter, univ_inter, inter_comm A, sum_const, smul_eq_mul,
    mul_one] using h

#print axioms sum_endpoint_prices

theorem star_price_reserve {R D : Finset E} {F : Finset V}
    (h : 2 * R.card + 2 ≤ D.card)
    (hF : ∀ v ∈ F, (D ∩ star g v).card ≤ 2 * (R ∩ star g v).card)
    (p : V → ℝ) {b : ℝ} (hb : 0 ≤ b) (hp : ∀ v, p v ≤ b)
    (hout : ∀ v ∉ F, p v = b) (hl : ∀ e, (g e).1 ≠ (g e).2) :
    2 * (∑ e ∈ R, (p (g e).1 + p (g e).2)) -
      (∑ e ∈ D, (p (g e).1 + p (g e).2)) + 4 * b ≤ 0 := by
  have hsum : ∀ a : V → ℝ,
      2 * (∑ e ∈ R, (a (g e).1 + a (g e).2)) - (∑ e ∈ D, (a (g e).1 + a (g e).2)) =
      ∑ v, (2 * ((R ∩ star g v).card : ℝ) - (D ∩ star g v).card) * a v := by
    intro a
    rw [sum_endpoint_prices hl, sum_endpoint_prices hl]
    simp_rw [mul_sum, sub_mul, mul_assoc, sum_sub_distrib]
  rw [hsum]
  have hle (v : V) (_ : v ∈ univ) :
      (2 * ((R ∩ star g v).card : ℝ) - (D ∩ star g v).card) * p v ≤
      (2 * ((R ∩ star g v).card : ℝ) - (D ∩ star g v).card) * b := by
    by_cases hv : v ∈ F
    · exact mul_le_mul_of_nonneg_left (hp v) (sub_nonneg.mpr (by exact_mod_cast hF v hv))
    rw [hout v hv]
  have hh := sum_le_sum hle
  rw [← hsum (fun _ => b),sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hh
  have hcard : (2 : ℝ) * R.card + 2 ≤ D.card := by exact_mod_cast h
  linarith only [hh,mul_le_mul_of_nonneg_right hcard hb]

#print axioms star_price_reserve

end
end RailBridge.Paired
