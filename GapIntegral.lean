import HeightIntegral

namespace FractionalCuts

open Finset CutObjectives MeasureTheory

theorem gap_integral (p : ℕ) (hp : 1 ≤ p) (M : Finset (Fin p)) :
    IntegrableOn (gapWeight p M) (Set.Ico (0 : ℝ) 1) ∧
      (∫ t in Set.Ico (0 : ℝ) 1, gapWeight p M t) = (M.card : ℝ) / p := by
  have hp_real : (0 : ℝ) < p := by exact_mod_cast hp
  have hstep (j : Fin p) :
      IntegrableOn
          (fun t => if (j : ℝ) / p ≤ t ∧ t < ((j : ℝ) + 1) / p then (1 : ℝ) else 0)
          (Set.Ico (0 : ℝ) 1) ∧
        (∫ t in Set.Ico (0 : ℝ) 1,
          if (j : ℝ) / p ≤ t ∧ t < ((j : ℝ) + 1) / p then (1 : ℝ) else 0) =
          ((j : ℝ) + 1) / p - (j : ℝ) / p := by
    apply step_integral
    · positivity
    · apply div_le_div_of_nonneg_right _ hp_real.le
      linarith
    · rw [div_le_one hp_real]
      exact_mod_cast Nat.succ_le_iff.mpr j.isLt
  have hunit (j : Fin p) :
      ((j : ℝ) + 1) / p - (j : ℝ) / p = 1 / (p : ℝ) := by
    field_simp
  constructor
  · apply integrable_finset_sum M
    intro j _
    exact (hstep j).1
  · unfold gapWeight
    rw [integral_finset_sum M]
    · simp_rw [(hstep _).2, hunit]
      simp [div_eq_mul_inv]
    · intro j _
      exact (hstep j).1

#print axioms gap_integral

end FractionalCuts
