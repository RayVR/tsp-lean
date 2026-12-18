import RailPatch
import RailPatternMass

/-!
# Expected cost of the two alternatives

A rail edge has at most four thirds of a copy in expectation.
The repair mass determines the mean use of a rung.
-/

namespace RailBridge.Join.TwoRails

open Finset

noncomputable section

variable {W D : Bool → Type} [∀ r, Fintype (D r)]
    (g : ∀ r, D r → W r × W r) (a : ∀ r, Bool → W r)

private theorem cost (t : Fin 7) (bad u : Bool) (c : (Σ r, W r) → (Σ r, W r) → ℝ) :
    (∑ x, c (patch g a t bad u x).1 (patch g a t bad u x).2) =
      (∑ r, (rail t u r : ℝ) * ∑ e, c ⟨r,(g r e).1⟩ ⟨r,(g r e).2⟩) +
      ∑ b, (rung t bad u b : ℝ) * c (tip a (false,b)) (tip a (true,b)) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type, patch,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem total {I : Type} [Fintype I] (p : I → ℝ)
    (m : I → Bool → Bool → ℕ) (c : Bool → ℝ) (hc : ∀ r, 0 ≤ c r) (w : ℝ)
    (hm : ∀ r, (∑ i, p i * (((m i false r : ℝ) + m i true r) / 2)) ≤ w) :
    (∑ i, ∑ u, p i / 2 * ∑ r, (m i u r : ℝ) * c r) ≤ w * ∑ r, c r := by
  simp_rw [mul_sum, ← mul_assoc]
  have swap (i : I) := sum_comm (s := univ) (t := univ)
    (f := fun u r => p i / 2 * (m i u r : ℝ) * c r)
  simp_rw [swap]
  rw [sum_comm]
  apply sum_le_sum
  intro r _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hm r) (hc r))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [Fintype.sum_bool]
  exact le_of_eq (by ring)

theorem patch_cost {I : Type} [Fintype I] {p : I → ℝ} {t : I → Fin 7} {q : Fin 7 → ℝ}
    (hp : ∀ j, (∑ i, if t i = j then p i else 0) = q j)
    (hw : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (h₀ : q 0 = q 1) (h₂ : q 2 = q 3) (h₆ : q 6 = 1/3)
    (bad : I → Bool) {β : ℝ}
    (hz : 1/3 + q 0 + (∑ i, if t i = 6 ∧ bad i then p i else 0) ≤ β)
    (c : (Σ r, W r) → (Σ r, W r) → ℝ) (hn : ∀ i j, 0 ≤ c i j) :
    (∑ i, ∑ u, p i / 2 * ∑ x, c (patch g a (t i) (bad i) u x).1
      (patch g a (t i) (bad i) u x).2) ≤
      4/3 * (∑ r, ∑ e, c ⟨r,(g r e).1⟩ ⟨r,(g r e).2⟩) +
      β * ∑ b, c (tip a (false,b)) (tip a (true,b)) := by
  simp_rw [cost, mul_add, sum_add_distrib]
  apply add_le_add
  · exact total p (fun i => rail (t i))
      (fun r => ∑ e, c ⟨r,(g r e).1⟩ ⟨r,(g r e).2⟩)
      (fun _ => sum_nonneg fun _ _ => hn _ _) _ (rail_budget hp hw ht h₀ h₆)
  · exact total p (fun i => rung (t i) (bad i))
      (fun b => c (tip a (false,b)) (tip a (true,b)))
      (fun _ => hn _ _) _ (fun b => (rung_budget hp ht h₀ h₂ h₆ bad b).le.trans hz)

#print axioms patch_cost

end
end RailBridge.Join.TwoRails
