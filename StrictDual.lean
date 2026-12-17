import PositiveAlternative
import NaturalMultipliers

/-!
# Strict finite dual bounds
-/

namespace HalfCuts

open Finset

noncomputable section

/-- A strict bound on a bounded nonnegative system has natural strict dual multipliers. -/
theorem strict_dual {I E : Type} [Fintype I] [Fintype E]
    (A : I → E → ℝ) (b : I → ℝ) (c : E → ℝ) (B : ℝ)
    (hf : ∃ z : E → ℝ, (∀ e, 0 ≤ z e) ∧ ∀ i, ∑ e, A i e * z e ≤ b i)
    (hz : ∀ z : E → ℝ, (∀ e, 0 ≤ z e) →
      (∀ i, ∑ e, A i e * z e ≤ 0) → ∀ e, z e = 0)
    (hu : ∀ z : E → ℝ, (∀ e, 0 ≤ z e) →
      (∀ i, ∑ e, A i e * z e ≤ b i) → ∑ e, c e * z e < B) :
    ∃ (k : ℕ) (y : I → ℕ), 0 < k ∧
      (∀ e, (k : ℝ) * c e < ∑ i, (y i : ℝ) * A i e) ∧
      (∑ i, (y i : ℝ) * b i) < (k : ℝ) * B := by
  classical
  let D : Option I → Option E → ℝ
    | some i, some e => A i e
    | some i, none => -b i
    | none, some e => -c e
    | none, none => B
  have hzero : ∀ z : Option E → ℝ, (∀ e, 0 ≤ z e) →
      (∀ i, ∑ e, D i e * z e ≤ 0) → ∀ e, z e = 0 := by
    intro z hnonneg hrows
    by_cases ht : z none = 0
    · let w : E → ℝ := fun e => z (some e)
      have hw : ∀ e, 0 ≤ w e := fun e => hnonneg (some e)
      have hAw : ∀ i, ∑ e, A i e * w e ≤ 0 := by
        intro i
        have hi := hrows (some i)
        rw [Fintype.sum_option] at hi
        simpa [D, w, ht] using hi
      have hwz := hz w hw hAw
      rintro (_ | e)
      · exact ht
      · exact hwz e
    · have htpos : 0 < z none := lt_of_le_of_ne (hnonneg none) (Ne.symm ht)
      let w : E → ℝ := fun e => z (some e) / z none
      have hw : ∀ e, 0 ≤ w e := fun e => div_nonneg (hnonneg (some e)) htpos.le
      have hAw : ∀ i, ∑ e, A i e * w e ≤ b i := by
        intro i
        have hi := hrows (some i)
        rw [Fintype.sum_option] at hi
        simp only [D] at hi
        apply (mul_le_mul_right htpos).mp
        rw [Finset.sum_mul]
        have hscale : ∑ e, A i e * w e * z none = ∑ e, A i e * z (some e) := by
          apply sum_congr rfl
          intro e he
          dsimp [w]
          field_simp
        rw [hscale]
        linarith
      have hlast := hrows (none : Option I)
      rw [Fintype.sum_option] at hlast
      simp only [D] at hlast
      have hB : B ≤ ∑ e, c e * w e := by
        apply (mul_le_mul_right htpos).mp
        rw [Finset.sum_mul]
        have hscale : ∑ e, c e * w e * z none = ∑ e, c e * z (some e) := by
          apply sum_congr rfl
          intro e he
          dsimp [w]
          field_simp
        rw [hscale]
        have hneg : ∑ e, -c e * z (some e) = -∑ e, c e * z (some e) := by
          rw [← sum_neg_distrib]
          apply sum_congr rfl
          intro e he
          ring
        rw [hneg] at hlast
        linarith
      exact (not_lt_of_ge hB (hu w hw hAw)).elim
  obtain ⟨r, hr, hpos⟩ := positive_alternative D hzero
  obtain ⟨m, hm⟩ := natural_multipliers D r hr hpos
  let k : ℕ := m none
  let y : I → ℕ := fun i => m (some i)
  have hcols (e : E) : (k : ℝ) * c e < ∑ i, (y i : ℝ) * A i e := by
    have he := hm (some e)
    rw [Fintype.sum_option] at he
    simp only [D, k, y] at he
    linarith
  have hcorner : (∑ i, (y i : ℝ) * b i) < (k : ℝ) * B := by
    have he := hm (none : Option E)
    rw [Fintype.sum_option] at he
    simp only [D, k, y] at he
    have hneg : ∑ i, (m (some i) : ℝ) * -b i = -∑ i, (y i : ℝ) * b i := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro i hi
      simp [y]
    rw [hneg] at he
    linarith
  have hk : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro hkz
    obtain ⟨z, hzn, hzA⟩ := hf
    have hweighted :
        ∑ i, (y i : ℝ) * (∑ e, A i e * z e) ≤
          ∑ i, (y i : ℝ) * b i := by
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hzA i) (Nat.cast_nonneg _)
    have hswap :
        ∑ i, (y i : ℝ) * (∑ e, A i e * z e) =
          ∑ e, z e * (∑ i, (y i : ℝ) * A i e) := by
      calc
        _ = ∑ i, ∑ e, (y i : ℝ) * (A i e * z e) := by
          apply sum_congr rfl
          intro i hi
          rw [Finset.mul_sum]
        _ = ∑ e, ∑ i, (y i : ℝ) * (A i e * z e) := sum_comm
        _ = _ := by
          apply sum_congr rfl
          intro e he
          rw [Finset.mul_sum]
          apply sum_congr rfl
          intro i hi
          ring
    have hleft : 0 ≤ ∑ i, (y i : ℝ) * (∑ e, A i e * z e) := by
      rw [hswap]
      exact sum_nonneg fun e _ => mul_nonneg (hzn e) (le_of_lt (by simpa [hkz] using hcols e))
    have : (∑ i, (y i : ℝ) * b i) < 0 := by simpa [hkz] using hcorner
    linarith
  exact ⟨k, y, hk, hcols, hcorner⟩

#print axioms strict_dual

end

end HalfCuts
