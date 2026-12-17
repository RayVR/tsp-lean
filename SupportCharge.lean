import SAPrismGauge

/-!
At the unit lower bound, all positive edges have cost one.
A vertex potential only needs to bound the new cost on these edges.
-/

namespace FractionalCuts
open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {x c : V → V → ℝ}

/-- A fractional tour at the unit lower bound uses only edges of cost one. -/
theorem unit_support (hx : SubtourFeasible x)
    (hc : ∀ u v, u ≠ v → 1 ≤ c u v) (hv : objective c x = Fintype.card V)
    (u v : V) (huv : x u v ≠ 0) : c u v = 1 := by
  let D := fun i j => c i j * x i j - x i j
  have hn (i j) : 0 ≤ D i j := by
    by_cases h : i = j
    · subst j
      simp [D,hx.diag_zero]
    exact sub_nonneg.mpr (le_mul_of_one_le_left (hx.nonneg i j) (hc i j h))
  have hsum : ∑ i, ∑ j, D i j = 0 := by
    simp only [D,sum_sub_distrib,hx.row_sum,sum_const,card_univ,nsmul_eq_mul]
    unfold objective at hv
    linarith
  have hrow := (sum_eq_zero_iff_of_nonneg
    (fun i _ => sum_nonneg (fun j _ => hn i j))).mp hsum u (mem_univ u)
  have h := (sum_eq_zero_iff_of_nonneg (fun j _ => hn u j)).mp hrow v (mem_univ v)
  exact mul_right_cancel₀ huv ((sub_eq_zero.mp h).trans (one_mul _).symm)

/-- The potential sum bounds the price of a change to the metric. -/
theorem objective_support_gauge (hx : SubtourFeasible x)
    (hc : ∀ u v, u ≠ v → 1 ≤ c u v) (hv : objective c x = Fintype.card V)
    (w : V → V → ℝ) (p : V → ℝ)
    (hw : ∀ u v, c u v = 1 → w u v ≤ 1 + p u + p v) :
    objective w x ≤ (Fintype.card V : ℝ) + 2 * ∑ v, p v := by
  let b := fun u v => c u v + p u + p v
  have he : objective b x = objective c x + 2 * ∑ v, p v :=
    SAPrismGauge.objective_gauge hx p (fun _ _ _ => rfl)
  rw [← hv,← he]
  unfold objective
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  by_cases hz : x u v = 0
  · simp [hz]
  apply mul_le_mul_of_nonneg_right _ (hx.nonneg _ _)
  have hu := unit_support hx hc hv u v hz
  unfold b
  rw [hu]
  exact hw u v hu

#print axioms unit_support
#print axioms objective_support_gauge

end FractionalCuts
