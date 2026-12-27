import BalancedTurns.Closure
import BalancedTurns.Align

/-!
# The degrees of the completed shore

The change of edge names preserves the reference factor.
At least three internal edges remain at every vertex.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B L R : Finset V} {u v : V}

open scoped Classical

variable {k : E → Fin 4} {a b : E}

open SixBlock

variable {S : Finset V} {c d e : E} {z : V → Bool}

omit [Fintype V] in
theorem FourLinks.degree (h : FourLinks g S a b c d) (hg : Quartic g)
    (r w : S) : (star (closeLinks g S r a b c d) w).card = 4 := by
  rw [h.star_eq,card_image_of_injOn (h.inject w),hg.degree]

omit [Fintype V] in
theorem FourLinks.three (h : FourLinks g S a b c d) (hg : Quartic g)
    (r w : S) : 3 ≤ (star (closeLinks g S r a b c d) w \ {a,b}).card := by
  let T := star (closeLinks g S r a b c d) w
  have hf : (T ∩ {a,b}).card ≤ 1 := by
    rw [card_le_one]
    have hn (i) (hi : i ∈ T ∩ {a,b}) :
        ∃ u ∈ star g w.val, u ∈ border g S ∧ linkName a b c d u = i := by
      obtain ⟨hi,hk⟩ := mem_inter.mp hi
      rw [show T = _ from h.star_eq r w] at hi
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
      refine ⟨u,hu,?_,rfl⟩
      by_contra ht
      rw [h.off ht] at hk
      simp only [mem_insert,mem_singleton] at hk
      rcases hk with rfl|rfl <;> simp [h.cut] at ht
    intro i hi j hj
    obtain ⟨u,hu,hu',rfl⟩ := hn i hi
    obtain ⟨v,hv,hv',rfl⟩ := hn j hj
    exact congrArg _ (h.distinct hu' hv' (((pin_star w.property hu').mpr hu).trans
      ((pin_star w.property hv').mpr hv).symm))
  have ht := card_sdiff_add_card_inter T {a,b}
  have hc : T.card = 4 := h.degree hg r w
  change 3 ≤ (T \ {a,b}).card
  omega

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem link_factor (ha : a ∈ X ↔ c ∈ X) (hb : b ∈ X ↔ d ∈ X) (e : E) :
    linkName a b c d e ∈ X ↔ e ∈ X := by
  unfold linkName
  split_ifs with h h
  · subst e
    exact ha
  · subst e
    exact hb
  rfl

omit [Fintype V] in
theorem FourLinks.two (h : FourLinks g S a b c d)
    (hx : ∀ v, (X ∩ star g v).card = 2) (ha : a ∈ X ↔ c ∈ X) (hb : b ∈ X ↔ d ∈ X)
    (r w : S) : (X ∩ star (closeLinks g S r a b c d) w).card = 2 := by
  have he : X ∩ (star g w.val).image (linkName a b c d) =
      (X ∩ star g w.val).image (linkName a b c d) := by
    ext e
    constructor
    · intro hu
      obtain ⟨hi,hu⟩ := mem_inter.mp hu
      obtain ⟨u,hv,rfl⟩ := mem_image.mp hu
      exact mem_image_of_mem _ (mem_inter.mpr ⟨(link_factor ha hb u).mp hi,hv⟩)
    intro ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    obtain ⟨hi,hu⟩ := mem_inter.mp hu
    exact mem_inter.mpr ⟨(link_factor ha hb u).mpr hi,mem_image_of_mem _ hu⟩
  rw [h.star_eq,he,card_image_of_injOn ((h.inject w).mono (show
    (↑(X ∩ star g w.val) : Set E) ⊆ ↑(star g w.val) from fun _ hi => (mem_inter.mp hi).2)),hx]

omit [DecidableEq E] [DecidableEq V] in
theorem minimum_cut (ht : Ten.CutBound g) (f : V → Bool) (hf : PathSubtour.Nonconstant f) :
    4 ≤ boundary g f := by
  apply ht f 1 le_rfl (by decide)
  obtain ⟨u,v,hu⟩ := hf
  intro t
  apply card_pos.mpr
  rcases (show ∀ x y w : Bool, x ≠ y → x = w ∨ y = w by decide) _ _ t hu with hv|hv
  · exact ⟨u,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  exact ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩

omit [Fintype V] in
theorem FourLinks.quartic (h : FourLinks g S a b c d) (hg : Quartic g)
    (r : S) (ht : Ten.CutBound (closeLinks g S r a b c d)) :
    Quartic (closeLinks g S r a b c d) := by
  exact ⟨h.degree hg r,minimum_cut ht⟩

#print axioms FourLinks.three
#print axioms FourLinks.two


end
end RailBridge.FactorSwap
