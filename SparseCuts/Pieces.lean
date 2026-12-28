import SparseCuts.Zone

/-!
# Reduce to one connected piece

When a shore has at least two components, the boundaries of two
components give at least six edges. This exceeds both cut requirements.
-/

namespace RailBridge.SparseCuts
open Finset
noncomputable section

open Uniform Paired CycleMidpoint StableTrees FactorBridges
variable {E V : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    {g : E → V × V} {i j r k t : ℕ} {e f : E} {A S P D X : Finset E} {U W J : Finset V}

variable [Fintype V] {C K Z : Finset V}

omit [Fintype V] [DecidableEq E] in
theorem rem_border (hw : W ⊆ U) (hb : border g W ⊆ border g U) :
    border g (U \ W) ⊆ border g U ∧ Disjoint (border g W) (border g (U \ W)) := by
  constructor
  · intro e he
    have h := fun h : e ∈ border g W => hb h
    simp only [mem_border,mem_sdiff] at h he ⊢
    tauto
  refine disjoint_left.mpr fun e he he' => ?_
  have h := hb he
  have h₁ := fun h : (g e).1 ∈ W => hw h
  have h₂ := fun h : (g e).2 ∈ W => hw h
  simp only [mem_border,mem_sdiff] at he he' h
  tauto

omit [Fintype V] in
theorem pieces (hk : 1 ≤ k) (hk' : k ≤ 2) (hu : k ≤ U.card)
    (h : ∀ W ⊆ U, Joins g univ W → ∀ i : ℕ, 1 ≤ i → i ≤ k → i ≤ W.card →
      2*i+1 ≤ (across g K W).card) : 2*k+1 ≤ (across g K U).card := by
  obtain ⟨u,hu'⟩ := card_pos.mp (hk.trans hu)
  obtain ⟨W,hw,hw',hc,hb⟩ := component g hu'
  by_cases he : U ⊆ W
  · exact h U Subset.rfl (Subset.antisymm hw he ▸ hc) k hk le_rfl hu
  obtain ⟨v,hv,hv'⟩ := not_subset.mp he
  obtain ⟨R,hr,hr',hc',hb'⟩ := component g (mem_sdiff.mpr ⟨hv,hv'⟩)
  have h₁ := h W hw hc 1 le_rfl hk (card_pos.mpr ⟨_,hw'⟩)
  have h₂ := h R (hr.trans sdiff_subset) hc' 1 le_rfl hk (card_pos.mpr ⟨_,hr'⟩)
  obtain ⟨hs,hd⟩ := rem_border hw hb
  have hs' : across g K W ∪ across g K R ⊆ across g K U :=
    union_subset (inter_subset_inter Subset.rfl hb) (inter_subset_inter Subset.rfl (hb'.trans hs))
  have hd' : Disjoint (across g K W) (across g K R) :=
    hd.mono inter_subset_right (inter_subset_right.trans hb')
  have hh := card_le_card hs'
  rw [card_union_of_disjoint hd'] at hh
  omega

#print axioms pieces

end
end RailBridge.SparseCuts
