import RailPrice
import RailPatchCost

/-!
# The exact test for two rails in a specified exterior

The exterior can have any finite distribution. The test uses the mass
of one pair and the mass of one partition on the four-contact states.
-/

namespace RailBridge.Join.TwoRails

open Finset TSPRealTours

noncomputable section

variable {W D : Bool → Type} [∀ r, Fintype (D r)] {X I : Type} [Fintype I]
    {F : I → Type} [∀ i, Fintype (F i)]
    (g : ∀ r, D r → W r × W r) (a : ∀ r, Bool → W r)
    (hg : ∀ r, Connected (g r) univ)
    (he : ∀ r (f : W r → ZMod 2),
      (∑ e, (f (g r e).1 + f (g r e).2)) = f (a r false) + f (a r true))
    {t : I → Fin 7} {p : I → ℝ} {q : Fin 7 → ℝ}
    (d : ∀ i, F i → X × X) (b : ∀ i, Fin (arity (t i)) → X)
    (hd : ∀ i, Attached (d i) (b i))
    (hp : ∀ j, (∑ i, if t i = j then p i else 0) = q j)
    (hw : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (h₀ : q 0 = q 1) (h₂ : q 2 = q 3) (h₆ : q 6 = 1/3)

open Classical in
include hg he hd hp hw ht h₀ h₂ h₆ in
theorem patch_iff :
    (∃ (J : Type) (_ : Fintype J) (w : I → J → ℝ)
      (E : I → J → Type) (_ : ∀ i j, Fintype (E i j))
      (e : ∀ i j, E i j → (Σ r, W r) × (Σ r, W r)),
      (∀ i j, 0 ≤ w i j) ∧ (∀ i, ∑ j, w i j = p i) ∧
      (∀ i j, 0 < w i j → Attached (e i j) (contacts a (t i)) ∧
        Connected (edges (e i j) (contacts a (t i)) (d i) (b i)) univ) ∧
      ∀ c : (Σ r, W r) → (Σ r, W r) → ℝ, (∀ i j, 0 ≤ c i j) →
        (∑ i, ∑ j, w i j * ∑ x, c (e i j x).1 (e i j x).2) ≤
          4/3 * (∑ r, ∑ x, c ⟨r,(g r x).1⟩ ⟨r,(g r x).2⟩) +
          2/3 * ∑ l, c (tip a (false,l)) (tip a (true,l))) ↔
    q 0 + (∑ i, if t i = 6 ∧ Obstructs (d i) (b i) (split (t i)) then p i else 0) ≤ 1/3 := by
  let bad := fun i => decide (Obstructs (d i) (b i) (split (t i)))
  have hbad (i) : bad i = true ↔ Obstructs (d i) (b i) (split (t i)) := decide_eq_true_iff
  simp_rw [← hbad]
  constructor
  · rintro ⟨J, hJ, w, E, hE, e, hw', hmass, hc, hcost⟩
    have hu := hcost cutCost (fun _ _ => Nat.cast_nonneg _)
    have hl : (∑ i, p i * price (t i) (bad i)) ≤
        ∑ i, ∑ j, w i j * ∑ x, cutCost (e i j x).1 (e i j x).2 := by
      apply sum_le_sum
      intro i _
      rw [← hmass, sum_mul]
      apply sum_le_sum
      intro j _
      rcases (hw' i j).eq_or_lt with hz|hz
      · simp [← hz]
      obtain ⟨ha, hconn⟩ := hc i j hz
      exact mul_le_mul_of_nonneg_left
        (price_le ha (bad i) fun hi he =>
          (connected_iff (arity_pos _) ha (hd i)).mp hconn _ he ((hbad i).mp hi)) hz.le
    rw [price_sum hp ht h₀ h₆ bad] at hl
    have hfinal := hl.trans hu
    norm_num [cutCost, tip, jump, Fintype.sum_bool] at hfinal
    linarith only [hfinal]
  · intro hz
    let A := fun i u =>
      (Σ r, Fin (rail (t i) u r) × D r) ⊕ (Σ l, Fin (rung (t i) (bad i) u l))
    refine ⟨Bool, inferInstance, fun i _ => p i / 2, A, fun _ _ => inferInstance,
      fun i u => patch g a (t i) (bad i) u, fun i _ => div_nonneg (hw i) (by norm_num), ?_, ?_,
      patch_cost g a hp hw ht h₀ h₂ h₆ bad (by linarith only [hz])⟩
    · intro i
      rw [Fintype.sum_bool, add_halves]
    · intro i u _
      exact ⟨patch_attached g a hg he _ _ _,
        patch_connected g a hg he (hd i) _ u (hbad i).mpr⟩

#print axioms patch_iff

end
end RailBridge.Join.TwoRails
