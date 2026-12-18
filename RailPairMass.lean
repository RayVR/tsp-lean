import RailPatternMass

/-!
# Share the repairs between two shores

The Boolean index has a choice only for the pattern with all four contacts.
Give the left shore the least repair mass that meets the right budget.
-/

namespace RailBridge.Join.TwoRails

open Finset

noncomputable section

theorem repair_share {q : Fin 7 → ℝ} (hn : ∀ j, 0 ≤ q j) (ht : ∑ j, q j = 1)
    (h₆ : q 6 = 1/3) {β γ : ℝ} (h : 1/3 + q 0 ≤ β ∧ 1/3 + q 0 ≤ γ ∧ 1 + 2 * q 0 ≤ β + γ) :
    ∃ p : Fin 7 × Bool → ℝ,
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      (∀ j, (∑ i, if i.1 = j then p i else 0) = q j) ∧
      1/3 + q 0 + (∑ i, if i.1 = 6 ∧ i.2 then p i else 0) ≤ β ∧
      1/3 + q 0 + (∑ i, if i.1 = 6 ∧ !i.2 then p i else 0) ≤ γ := by
  let x := max 0 (2/3 + q 0 - γ)
  have hx : 0 ≤ x := le_max_left _ _
  have hq : x ≤ q 6 := by rw [h₆]; exact max_le (by norm_num) (by linarith [h.2.1])
  have hl : 1/3 + q 0 + x ≤ β := by
    rw [← le_sub_iff_add_le']
    exact max_le (by linarith [h.1]) (by linarith [h.2.2])
  have hr : 1/3 + q 0 + (q 6 - x) ≤ γ := by
    have hlow : 2/3 + q 0 - γ ≤ x := le_max_right _ _
    linarith only [h₆,hlow]
  let p := fun i : Fin 7 × Bool =>
    if i.1 = 6 then (if i.2 then x else q 6 - x) else (if i.2 then 0 else q i.1)
  have hm (i) : (∑ b, p (i,b)) = q i := by
    by_cases hi : i = 6 <;> simp [p, Fintype.sum_bool, hi]
  refine ⟨p, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    unfold p
    split_ifs
    · exact hx
    · exact sub_nonneg.mpr hq
    · exact le_rfl
    · exact hn _
  · simp_rw [Fintype.sum_prod_type, hm, ht]
  · intro j
    rw [Fintype.sum_prod_type, sum_comm]
    simpa using hm j
  · simpa [Fintype.sum_prod_type, Fintype.sum_bool, p] using hl
  · simpa [Fintype.sum_prod_type, Fintype.sum_bool, p] using hr

#print axioms repair_share


end
end RailBridge.Join.TwoRails
