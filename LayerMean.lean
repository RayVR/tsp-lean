import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic

/-!
Layer means of monomials are polynomials in the layer size.
-/

namespace DirectedGap

open Finset Polynomial

noncomputable section

/-- The mean of a function on one layer of the Boolean cube. -/
def layerMean (L m : ℕ) (f : Finset (Fin L) → ℝ) : ℝ :=
  (∑ S ∈ (Finset.univ : Finset (Fin L)).powersetCard m, f S) / (Nat.choose L m : ℝ)

@[simp] theorem layerMean_zero (L m : ℕ) : layerMean L m (fun _ ↦ 0) = 0 := by
  simp [layerMean]

theorem layerMean_const {L m : ℕ} (hm : m ≤ L) (a : ℝ) :
    layerMean L m (fun _ ↦ a) = a := by
  have hchoose : (Nat.choose L m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hm).ne'
  simp [layerMean, card_powersetCard, hchoose]

theorem layerMean_nonneg {L m : ℕ} {f : Finset (Fin L) → ℝ}
    (hf : ∀ S, 0 ≤ f S) : 0 ≤ layerMean L m f := by
  apply div_nonneg
  · exact sum_nonneg fun S _ ↦ hf S
  · positivity

theorem layerMean_sum (L m : ℕ) (f g : Finset (Fin L) → ℝ) :
    layerMean L m (fun S ↦ f S + g S) = layerMean L m f + layerMean L m g := by
  simp only [layerMean, sum_add_distrib, add_div]

theorem layerMean_smul (L m : ℕ) (a : ℝ) (f : Finset (Fin L) → ℝ) :
    layerMean L m (fun S ↦ a * f S) = a * layerMean L m f := by
  unfold layerMean
  simp_rw [← mul_sum]
  ring

theorem layerMean_square {L m : ℕ} (_hm : m ≤ L) (f : Finset (Fin L) → ℝ) :
    layerMean L m f ^ 2 ≤ layerMean L m (fun S ↦ f S ^ 2) := by
  let layer := (Finset.univ : Finset (Fin L)).powersetCard m
  have hcard : (layer.card : ℝ) = Nat.choose L m := by
    simp [layer]
  simpa only [layerMean, layer, hcard] using
    (sum_div_card_sq_le_sum_sq_div_card (s := layer) (f := f))

private theorem card_containing {L m : ℕ} (A : Finset (Fin L)) (hAm : A.card ≤ m) :
    (((Finset.univ : Finset (Fin L)).powersetCard m).filter (A ⊆ ·)).card =
      Nat.choose (L - A.card) (m - A.card) := by
  let U := (Finset.univ : Finset (Fin L))
  let F := (U.powersetCard m).filter (A ⊆ ·)
  let T := (U \ A).powersetCard (m - A.card)
  have hAU : A ⊆ U := subset_univ A
  have hi (S : Finset (Fin L)) (hS : S ∈ F) : S \ A ∈ T := by
    have h := mem_filter.1 hS
    have hpow := mem_powersetCard.1 h.1
    apply mem_powersetCard.2
    refine ⟨sdiff_subset_sdiff hpow.1 (Subset.rfl), ?_⟩
    rw [card_sdiff h.2, hpow.2]
  have hj (S : Finset (Fin L)) (hS : S ∈ T) : A ∪ S ∈ F := by
    have hpow := mem_powersetCard.1 hS
    apply mem_filter.2
    refine ⟨mem_powersetCard.2 ⟨union_subset hAU (hpow.1.trans (sdiff_subset)), ?_⟩, subset_union_left⟩
    have hdisj : Disjoint A S := by
      rw [Finset.disjoint_left]
      intro x hxA hxS
      exact (mem_sdiff.1 (hpow.1 hxS)).2 hxA
    rw [card_union_of_disjoint hdisj, hpow.2, Nat.add_sub_of_le hAm]
  have hleft (S : Finset (Fin L)) (hS : S ∈ F) : A ∪ (S \ A) = S := by
    have hAS := (mem_filter.1 hS).2
    exact union_sdiff_of_subset hAS
  have hright (S : Finset (Fin L)) (hS : S ∈ T) : (A ∪ S) \ A = S := by
    have hSA : S ⊆ U \ A := (mem_powersetCard.1 hS).1
    ext x
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨ha | hs, hna⟩
      · exact False.elim (hna ha)
      · exact hs
    · intro hs
      exact ⟨Or.inr hs, (mem_sdiff.1 (hSA hs)).2⟩
  calc
    F.card = T.card := card_nbij' (fun S ↦ S \ A) (fun S ↦ A ∪ S) hi hj
      (fun S hS ↦ by simpa [union_comm] using hleft S hS)
      (fun S hS ↦ hright S hS)
    _ = _ := by simp [T, U, card_sdiff hAU]

private theorem sum_indicator_containing {L m : ℕ} (A : Finset (Fin L)) :
    (∑ S ∈ (Finset.univ : Finset (Fin L)).powersetCard m,
      if A ⊆ S then (1 : ℝ) else 0) =
      ((((Finset.univ : Finset (Fin L)).powersetCard m).filter (A ⊆ ·)).card : ℝ) := by
  rw [← sum_filter]
  simp

private theorem layerMean_indicator_lt {L m : ℕ} (A : Finset (Fin L)) (hmA : m < A.card) :
    layerMean L m (fun S ↦ if A ⊆ S then 1 else 0) = 0 := by
  unfold layerMean
  have hsum : (∑ S ∈ (Finset.univ : Finset (Fin L)).powersetCard m,
      if A ⊆ S then (1 : ℝ) else 0) = 0 := by
    apply sum_eq_zero
    intro S hS
    simp only [ite_eq_right_iff]
    intro hAS
    have hm := (mem_powersetCard.1 hS).2
    exact False.elim (Nat.not_le_of_gt hmA (hm ▸ card_le_card hAS))
  rw [hsum]
  simp

private theorem layerMean_indicator {L m : ℕ} (A : Finset (Fin L))
    (_hm : m ≤ L) (hAm : A.card ≤ m) :
    layerMean L m (fun S ↦ if A ⊆ S then 1 else 0) =
      (Nat.choose (L - A.card) (m - A.card) : ℝ) / Nat.choose L m := by
  rw [layerMean, sum_indicator_containing, card_containing A hAm]

private theorem choose_ratio_eq_descFactorial {L m a : ℕ}
    (haL : a ≤ L) (ham : a ≤ m) (hmL : m ≤ L) :
    (Nat.choose (L - a) (m - a) : ℝ) / Nat.choose L m =
      (m.descFactorial a : ℝ) / L.descFactorial a := by
  have hLm : (Nat.choose L m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hmL).ne'
  have hLa : (Nat.choose L a : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos haL).ne'
  have hid := Nat.choose_mul hmL ham
  have hidR : (Nat.choose L m : ℝ) * Nat.choose m a =
      Nat.choose L a * Nat.choose (L - a) (m - a) := by
    exact_mod_cast hid
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  rw [div_eq_div_iff hLm (mul_ne_zero (by positivity) hLa)]
  calc
    (Nat.choose (L - a) (m - a) : ℝ) * ((a.factorial : ℝ) * Nat.choose L a) =
        (a.factorial : ℝ) * (Nat.choose L a * Nat.choose (L - a) (m - a)) := by ring
    _ = (a.factorial : ℝ) * (Nat.choose L m * Nat.choose m a) := by rw [hidR]
    _ = (a.factorial : ℝ) * Nat.choose m a * Nat.choose L m := by ring

/-- A monomial layer mean has degree at most the monomial size. -/
theorem layer_mean_poly {L : ℕ} (A : Finset (Fin L)) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ A.card ∧ ∀ m ≤ L,
      p.eval (m : ℝ) = layerMean L m (fun S ↦ if A ⊆ S then 1 else 0) := by
  let p : Polynomial ℝ := (L.descFactorial A.card : ℝ)⁻¹ • descPochhammer ℝ A.card
  refine ⟨p, ?_, ?_⟩
  · exact (natDegree_smul_le _ _).trans (by simp [p])
  · intro m hmL
    have haL : A.card ≤ L := by simpa using card_le_univ A
    by_cases hAm : A.card ≤ m
    · rw [layerMean_indicator A hmL hAm, choose_ratio_eq_descFactorial haL hAm hmL]
      simp [p, descPochhammer_eval_eq_descFactorial, div_eq_mul_inv, mul_comm]
    · have hmA : m < A.card := Nat.lt_of_not_ge hAm
      rw [layerMean_indicator_lt A hmA]
      simp [p, descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_zero_iff_lt.mpr hmA]

#print axioms layerMean_zero
#print axioms layerMean_const
#print axioms layerMean_nonneg
#print axioms layerMean_sum
#print axioms layerMean_smul
#print axioms layerMean_square
#print axioms layer_mean_poly

end

end DirectedGap
