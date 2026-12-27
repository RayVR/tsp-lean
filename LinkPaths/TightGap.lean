import DeficitPartition
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Int.Order.Basic

/-!
# A decrease on the tight sets

A modular difference on a finite lattice of sets can decrease
only if one layer gives a decrease on its own.
-/

namespace RailBridge.Precolor
open Finset
noncomputable section

variable {E : Type} [DecidableEq E]

/-- Each member of the family is below the first set or above the second.
The two sets need not be comparable. -/
theorem tight_gap {T : Finset (Finset E)} {d : Finset E → ℤ}
    (hm : ∀ X ∈ T, ∀ Y ∈ T,
      X ∪ Y ∈ T ∧ X ∩ Y ∈ T ∧ d (X ∪ Y) + d (X ∩ Y) = d X + d Y)
    (h : ∃ X ∈ T, ∃ Y ∈ T, d (X ∪ Y) < d X) :
    ∃ X ∈ T, ∃ Y ∈ T, d (X ∪ Y) < d X ∧ ∀ Z ∈ T, Z ⊆ X ∨ Y ⊆ Z := by
  classical
  let L := T.filter fun X => ∃ Y ∈ T, d (X ∪ Y) < d X
  obtain ⟨X,hX,hmx⟩ := exists_max_image L card (by
    obtain ⟨u,hu,h⟩ := h
    exact ⟨u,mem_filter.mpr ⟨hu,h⟩⟩)
  obtain ⟨hx,hh⟩ := mem_filter.mp hX
  let R := T.filter fun Y => d (X ∪ Y) < d X
  obtain ⟨Y,hY,hmy⟩ := exists_min_image R card (by
    obtain ⟨u,hu,h⟩ := hh
    exact ⟨u,mem_filter.mpr ⟨hu,h⟩⟩)
  obtain ⟨hy,hd⟩ := mem_filter.mp hY
  refine ⟨X,hx,Y,hy,hd,fun Z hz => or_iff_not_imp_left.mpr fun hn => ?_⟩
  have h₁ := (hm X hx Z hz).1
  have h₂ := (hm X hx Y hy).1
  have he : d (X ∪ Z) ≤ d (X ∪ Z ∪ Y) := by
    by_contra! hc
    have hi : X ∪ Z ∈ L := mem_filter.mpr ⟨h₁,Y,hy,hc⟩
    exact hn (union_eq_left.mp (eq_of_subset_of_card_le
      (show X ⊆ X ∪ Z from subset_union_left) (hmx _ hi) |>.symm))
  have hv := (hm _ h₁ _ h₂).2.2
  rw [← union_union_distrib_left, ← union_inter_distrib_left, ← union_assoc,inter_comm Z Y] at hv
  have hl : Y ∩ Z ∈ R := mem_filter.mpr ⟨(hm Y hy Z hz).2.1,by omega⟩
  exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (hmy _ hl))

#print axioms tight_gap

end
end RailBridge.Precolor
