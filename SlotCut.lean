import DoubleSlots

/-!
# Cut bounds from double slots

Each fiber in `U` has two square slots from `T`.
A singleton cut contains at most two squares of `T`.
A cut of size at most three contains at most two squares of `T`.
-/

namespace FundamentalMatch

open Finset

/-- A singleton cut contains at most two squares of `T`. -/
theorem slot_cut_small {I W F : Type} [DecidableEq F] {v : (I × Bool × Bool) ≃ W}
    {pi : W → F} (U : Finset F) (T : Finset I)
    (hT : ∀ i ∈ T, (squareEnds v pi i).1 ∈ U ∧ (squareEnds v pi i).2 ∈ U)
    (htwo : ∀ z ∈ U, ((T ×ˢ (univ : Finset Bool)).filter fun x =>
      pi (v (x.1,x.2,false)) = z).card = 2)
    (A : Finset F) (hn : A.Nonempty) (hA : A.card < 2) :
    (T.filter fun i => ¬ ((squareEnds v pi i).1 ∈ A ↔ (squareEnds v pi i).2 ∈ A)).card ≤ 2 := by
  have hcard1 : A.card = 1 := by
    have hpos : 0 < A.card := card_pos.mpr hn
    omega
  obtain ⟨z, rfl⟩ := card_eq_one.mp hcard1
  by_cases hz : z ∈ U
  · classical
    let S : Finset (I × Bool) :=
      (T ×ˢ (univ : Finset Bool)).filter fun x => pi (v (x.1, x.2, false)) = z
    have hsub :
        (T.filter fun i => ¬ ((squareEnds v pi i).1 ∈ ({z} : Finset F) ↔
          (squareEnds v pi i).2 ∈ ({z} : Finset F))) ⊆ S.image Prod.fst := by
      intro i hi
      rcases mem_filter.mp hi with ⟨hiT, hcross⟩
      simp only [mem_singleton, squareEnds] at hcross
      by_cases h1 : pi (v (i, false, false)) = z
      · exact mem_image.mpr
          ⟨(i, false), mem_filter.mpr ⟨mem_product.mpr ⟨hiT, mem_univ false⟩, h1⟩, rfl⟩
      · have h2 : pi (v (i, true, false)) = z := by
          by_contra h2
          exact hcross ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩
        exact mem_image.mpr
          ⟨(i, true), mem_filter.mpr ⟨mem_product.mpr ⟨hiT, mem_univ true⟩, h2⟩, rfl⟩
    calc
      (T.filter fun i => ¬ ((squareEnds v pi i).1 ∈ ({z} : Finset F) ↔
          (squareEnds v pi i).2 ∈ ({z} : Finset F))).card
        ≤ (S.image Prod.fst).card := card_le_card hsub
      _ ≤ S.card := card_image_le
      _ = 2 := htwo z hz
  · have hempty :
        (T.filter fun i => ¬ ((squareEnds v pi i).1 ∈ ({z} : Finset F) ↔
          (squareEnds v pi i).2 ∈ ({z} : Finset F))) = ∅ := by
      rw [filter_eq_empty_iff]
      intro i hiT hcross
      have h1 : (squareEnds v pi i).1 ≠ z := fun h => hz (h ▸ (hT i hiT).1)
      have h2 : (squareEnds v pi i).2 ≠ z := fun h => hz (h ▸ (hT i hiT).2)
      exact hcross (by simp [h1, h2])
    rw [hempty]
    simp

/-- A cut of size at most three contains at most two squares of `T`. -/
theorem cycle_cut_three {I W F : Type} [Fintype I] [DecidableEq F] {v : (I × Bool × Bool) ≃ W}
    {pi : W → F} (U : Finset F) (T : Finset I)
    (hT : ∀ i ∈ T, (squareEnds v pi i).1 ∈ U ∧ (squareEnds v pi i).2 ∈ U)
    (htwo : ∀ z ∈ U, ((T ×ˢ (univ : Finset Bool)).filter fun x =>
      pi (v (x.1,x.2,false)) = z).card = 2)
    (g : F → Bool)
    (h3 : (univ.filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card ≤ 3) :
    (T.filter fun i => g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card ≤ 2 := by
  have heven : Even (T.filter fun i =>
      g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card :=
    (two_slots U T hT htwo).1 g
  have hle : (T.filter fun i =>
      g (squareEnds v pi i).1 ≠ g (squareEnds v pi i).2).card ≤ 3 :=
    (card_le_card (filter_subset_filter _ (subset_univ T))).trans h3
  rcases heven with ⟨k, hk⟩
  omega

#print axioms slot_cut_small
#print axioms cycle_cut_three

end FundamentalMatch
