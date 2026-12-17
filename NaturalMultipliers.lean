import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic

/-!
# Natural multipliers for strict finite systems
-/

namespace HalfCuts

open Finset

noncomputable section

/-- Natural multipliers satisfy the strict inequalities of a finite system. -/
theorem natural_multipliers {I E : Type} [Fintype I] [Fintype E]
    (A : I → E → ℝ) (y : I → ℝ) (hy : ∀ i, 0 ≤ y i)
    (h : ∀ e, 0 < ∑ i, y i * A i e) :
    ∃ m : I → ℕ, ∀ e, 0 < ∑ i, (m i : ℝ) * A i e := by
  classical
  let gain : E → ℝ := fun e => ∑ i, y i * A i e
  let size : E → ℝ := fun e => ∑ i, |A i e|
  have hex (e : E) : ∃ c : ℕ, size e < (c : ℝ) * gain e := by
    obtain ⟨c, hc⟩ := exists_nat_gt (size e / gain e)
    refine ⟨c, ?_⟩
    calc
      size e = (size e / gain e) * gain e := by
        rw [div_mul_cancel₀ _ (ne_of_gt (h e))]
      _ < (c : ℝ) * gain e := mul_lt_mul_of_pos_right hc (h e)
  let c : E → ℕ := fun e => Classical.choose (hex e)
  let n : ℕ := (∑ e, c e) + 1
  have hn (e : E) : size e < (n : ℝ) * gain e := by
    have hc := Classical.choose_spec (hex e)
    have hle : c e ≤ n := by
      dsimp [n]
      exact (single_le_sum (fun z _ => Nat.zero_le (c z)) (mem_univ e)).trans (Nat.le_add_right _ _)
    exact hc.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (h e).le)
  let m : I → ℕ := fun i => ⌊(n : ℝ) * y i⌋₊
  refine ⟨m, ?_⟩
  intro e
  have herr (i : I) : -|A i e| ≤ ((m i : ℝ) - (n : ℝ) * y i) * A i e := by
    have hz : 0 ≤ (n : ℝ) * y i := mul_nonneg (Nat.cast_nonneg n) (hy i)
    have hfloor : (m i : ℝ) ≤ (n : ℝ) * y i := by
      exact Nat.floor_le hz
    have hnear : (n : ℝ) * y i < (m i : ℝ) + 1 := by
      exact Nat.lt_floor_add_one _
    by_cases hA : 0 ≤ A i e
    · rw [abs_of_nonneg hA]
      have hmul := mul_le_mul_of_nonneg_right
        (show (-1 : ℝ) ≤ (m i : ℝ) - (n : ℝ) * y i by linarith) hA
      simpa using hmul
    · have hprod : 0 ≤ ((m i : ℝ) - (n : ℝ) * y i) * A i e :=
        mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hfloor) (le_of_not_ge hA)
      exact (neg_nonpos.mpr (abs_nonneg _)).trans hprod
  have herror : -size e ≤
      ∑ i, ((m i : ℝ) - (n : ℝ) * y i) * A i e := by
    calc
      -size e = ∑ i, -|A i e| := by simp [size]
      _ ≤ ∑ i, ((m i : ℝ) - (n : ℝ) * y i) * A i e :=
        sum_le_sum fun i _ => herr i
  have hsplit : ∑ i, (m i : ℝ) * A i e =
      (n : ℝ) * gain e +
        ∑ i, ((m i : ℝ) - (n : ℝ) * y i) * A i e := by
    dsimp [gain]
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    ring
  rw [hsplit]
  linarith [hn e]

#print axioms natural_multipliers

end

end HalfCuts
