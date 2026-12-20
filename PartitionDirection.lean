import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Nonzero direction on two partitions

Each fiber of two partitions of a nonempty finite set `U` has two or more elements.
Then a nonzero real vector on `U` has zero sum on each fiber.
-/

namespace RailBridge

open Finset

private lemma two_mul_card_image_le {E C : Type} [DecidableEq E] [DecidableEq C]
    (h : E → C) (U : Finset E)
    (hh : ∀ i ∈ U, ∃ j ∈ U, j ≠ i ∧ h j = h i) :
    2 * (U.image h).card ≤ U.card := by
  have hfib : ∀ c ∈ U.image h, 2 ≤ (U.filter (fun i => h i = c)).card := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hc
    obtain ⟨j, hj, hji, hjeq⟩ := hh i hi
    have hlt : 1 < (U.filter (fun x => h x = h i)).card :=
      one_lt_card.mpr ⟨i, mem_filter.mpr ⟨hi, rfl⟩, j, mem_filter.mpr ⟨hj, hjeq⟩, hji.symm⟩
    omega
  calc
    2 * (U.image h).card = ∑ _ ∈ U.image h, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ c ∈ U.image h, (U.filter (fun i => h i = c)).card := sum_le_sum hfib
    _ = U.card := (card_eq_sum_card_fiberwise (fun i hi => mem_image_of_mem h hi)).symm

private lemma sum_univ_filter_eq_subset {E C : Type} [Fintype E] [DecidableEq E] [DecidableEq C]
    (U : Finset E) (h : E → C) (d : E → ℝ) (hd : ∀ i ∉ U, d i = 0) (c : C) :
    (∑ i ∈ univ.filter (fun i => h i = c), d i) = ∑ i ∈ U.filter (fun i => h i = c), d i := by
  symm
  refine sum_subset (filter_subset_filter _ (subset_univ U)) ?_
  intro i hi hnot
  apply hd i
  intro hiU
  exact hnot (mem_filter.mpr ⟨hiU, (mem_filter.mp hi).2⟩)

/-- Each fiber of `f` and `g` on the nonempty set `U` has two or more elements.
Then a nonzero real vector on `U` has zero sum on each fiber. -/
theorem partition_direction {E A B : Type} [Fintype E] [DecidableEq E] [DecidableEq A] [DecidableEq B]
    (f : E → A) (g : E → B) (U : Finset E) (hn : U.Nonempty)
    (hf : ∀ i ∈ U, ∃ j ∈ U, j ≠ i ∧ f j = f i)
    (hg : ∀ i ∈ U, ∃ j ∈ U, j ≠ i ∧ g j = g i) :
    ∃ d : E → ℝ, d ≠ 0 ∧ (∀ i ∉ U, d i = 0) ∧
      (∀ a, (∑ i ∈ univ.filter (fun i => f i = a), d i) = 0) ∧
      (∀ b, (∑ i ∈ univ.filter (fun i => g i = b), d i) = 0) := by
  let X : Finset A := U.image f
  let Y : Finset B := U.image g
  obtain ⟨b0, hb0⟩ := hn.image g
  let Y' : Finset B := Y.erase b0
  have hX : 2 * X.card ≤ U.card := two_mul_card_image_le f U hf
  have hY : 2 * Y.card ≤ U.card := two_mul_card_image_le g U hg
  have hYcard : Y'.card + 1 = Y.card := card_erase_add_one hb0
  have hlt : X.card + Y'.card < U.card := by omega
  let ext : (↥U → ℝ) → E → ℝ := fun v i => if h : i ∈ U then v ⟨i, h⟩ else 0
  have hext_add : ∀ (v w : ↥U → ℝ) (i : E), ext (v + w) i = ext v i + ext w i := by
    intro v w i
    by_cases hi : i ∈ U <;> simp [ext, hi]
  have hext_smul : ∀ (r : ℝ) (v : ↥U → ℝ) (i : E), ext (r • v) i = r * ext v i := by
    intro r v i
    by_cases hi : i ∈ U <;> simp [ext, hi]
  let φ : (↥U → ℝ) →ₗ[ℝ] ((↥X ⊕ ↥Y') → ℝ) :=
    { toFun := fun v z =>
        Sum.elim
          (fun a : ↥X => ∑ i ∈ univ.filter (fun i => f i = a.1), ext v i)
          (fun b : ↥Y' => ∑ i ∈ univ.filter (fun i => g i = b.1), ext v i)
          z
      map_add' := fun v w => by
        funext z
        cases z with
        | inl a => simp [hext_add, sum_add_distrib]
        | inr b => simp [hext_add, sum_add_distrib]
      map_smul' := fun r v => by
        funext z
        cases z with
        | inl a => simp [hext_smul, ← mul_sum]
        | inr b => simp [hext_smul, ← mul_sum] }
  have hnot_inj : ¬ Function.Injective φ := by
    intro hinj
    have hrank := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_sum,
      Fintype.card_coe, Fintype.card_coe, Fintype.card_coe] at hrank
    exact not_lt_of_ge hrank hlt
  have hker_ne : LinearMap.ker φ ≠ ⊥ := by
    rwa [ne_eq, LinearMap.ker_eq_bot]
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let d : E → ℝ := ext v
  have hd_out : ∀ i ∉ U, d i = 0 := fun i hi => dif_neg hi
  have hd_ne : d ≠ 0 := by
    intro hd0
    apply hv_ne
    funext i
    have hi0 := congrFun hd0 i.1
    simpa [d, ext, i.2] using hi0
  have hv0 : φ v = 0 := LinearMap.mem_ker.mp hv_ker
  have hfa : ∀ a, (∑ i ∈ univ.filter (fun i => f i = a), d i) = 0 := by
    intro a
    by_cases ha : a ∈ X
    · simpa [φ, d] using congrFun hv0 (Sum.inl ⟨a, ha⟩)
    · refine sum_eq_zero fun i hi => hd_out i fun hiU => ha ?_
      exact mem_image.mpr ⟨i, hiU, (mem_filter.mp hi).2⟩
  have hgb_erase : ∀ b ∈ Y', (∑ i ∈ univ.filter (fun i => g i = b), d i) = 0 := by
    intro b hb
    simpa [φ, d] using congrFun hv0 (Sum.inr ⟨b, hb⟩)
  have htot : (∑ i ∈ U, d i) = 0 := by
    rw [← sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem f hi)]
    refine sum_eq_zero fun a _ => ?_
    rw [← sum_univ_filter_eq_subset U f d hd_out a]
    exact hfa a
  have hgb0 : (∑ i ∈ univ.filter (fun i => g i = b0), d i) = 0 := by
    have hsumY : ∑ b ∈ Y, ∑ i ∈ U.filter (fun i => g i = b), d i = 0 := by
      rw [sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem g hi), htot]
    rw [← add_sum_erase Y _ hb0] at hsumY
    have herase0 : ∑ b ∈ Y', ∑ i ∈ U.filter (fun i => g i = b), d i = 0 := by
      refine sum_eq_zero fun b hb => ?_
      rw [← sum_univ_filter_eq_subset U g d hd_out b]
      exact hgb_erase b hb
    rw [show Y.erase b0 = Y' from rfl, herase0, add_zero] at hsumY
    rwa [sum_univ_filter_eq_subset U g d hd_out b0]
  have hgb : ∀ b, (∑ i ∈ univ.filter (fun i => g i = b), d i) = 0 := by
    intro b
    by_cases hb : b ∈ Y
    · by_cases hbb0 : b = b0
      · simpa [hbb0] using hgb0
      · exact hgb_erase b (mem_erase.mpr ⟨hbb0, hb⟩)
    · refine sum_eq_zero fun i hi => hd_out i fun hiU => hb ?_
      exact mem_image.mpr ⟨i, hiU, (mem_filter.mp hi).2⟩
  exact ⟨d, hd_ne, hd_out, hfa, hgb⟩

#print axioms partition_direction

end RailBridge
