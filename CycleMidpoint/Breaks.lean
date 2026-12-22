import CycleMidpoint.Intersection
import CycleMidpoint.Signs

/-!
# Sizes of cuts that fail after a change
-/

namespace CycleMidpoint
open Finset RailBridge RailBridge.Uniform RailBridge.Paired

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {g : E → V × V} {A B C : Finset E} {v w : V} {P Q : Finset (Finset E)}


variable {H : Finset E} {U : Finset V}

omit [Fintype V] in
theorem border_decomposition (H : Finset E) (U : Finset V) :
    (border g U).card = (H ∩ border g U).card + (border g U \ H).card := by
  rw [inter_comm, add_comm, card_sdiff_add_card_inter]

omit [Fintype V] in
theorem union_border_decomposition (hd : Disjoint A B) (hu : A ∪ B = H)
    (U : Finset V) :
    (H ∩ border g U).card = (A ∩ border g U).card + (B ∩ border g U).card := by
  rw [← hu, union_inter_distrib_right, card_union_of_disjoint
    (hd.mono inter_subset_left inter_subset_left)]

/-- Four or more edges disappear. The other edges have total weight at most two. -/
theorem bad_cut_bounds (hq : Quartic g) (hH : EvenState g H)
    (hd : Disjoint A B) (hu : A ∪ B = H)
    (hSix : 6 ≤ (border g U).card)
    (hbad : ¬4 + (A ∩ border g U).card ≤
      (border g U).card + (B ∩ border g U).card) :
    4 ≤ (A ∩ border g U).card ∧ (border g U \ H).card + 2 * (B ∩ border g U).card ≤ 2 := by
  have hdecomp := border_decomposition (g := g) H U
  have hunion := union_border_decomposition (g := g) hd hu U
  have hEven : Even (border g U).card := by
    simpa using even_inter_border (quartic_even hq) U
  obtain ⟨k, hk⟩ := hEven
  obtain ⟨l, hl⟩ := even_inter_border hH U
  omega

omit [Fintype V] in
theorem split_crossings_two (hc : Circuit g H)
    (hsplit : (H ∩ border g U).Nonempty) : 2 ≤ (H ∩ border g U).card := by
  have hp := card_pos.mpr hsplit
  obtain ⟨k, hk⟩ := even_inter_border hc.even U
  omega

end CycleMidpoint
