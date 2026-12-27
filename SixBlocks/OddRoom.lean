import SixBlocks.OddSets

/-!
# Tight collections of odd sets
-/

namespace RailBridge.SixBlock
open Finset
noncomputable section

variable {V : Type} [DecidableEq V] {r : V → V → Prop}
    {s t a : Finset V} {F G : Finset (Finset V)}

theorem Room.pad (hs : Room r s) (hr : ∀ ⦃x y⦄, r x y → r y x)
    (h : Islands r s F) (ht : t ⊆ s)
    (hc : ∀ x ∈ F.biUnion id, ∀ y ∈ t, x ≠ y ∧ ¬r x y) :
    islandCost F + t.card ≤ s.card := by
  rcases t.eq_empty_or_nonempty with h₀|hn
  · simpa [h₀] using hs F h
  obtain ⟨a,ha,ho,he⟩ := odd_part hn
  have hi : Islands r s {a} := Islands.one (ha.trans ht) ho
  obtain ⟨hm,hd⟩ := h.merge hi (fun x hx y hy => hc x hx y (ha (by simpa using hy))) hr
  have hu := hs _ (hm.mono (union_subset (Subset.refl s) (Subset.refl s)))
  rw [islandCost,sum_union hd,sum_singleton] at hu
  exact (Nat.add_le_add_left he _).trans hu

theorem Room.neighbors (hs : Room r s) (hr : ∀ ⦃x y⦄, r x y → r y x)
    (h : Islands r s F) :
    ∃ f : F → V, Function.Injective f ∧
      ∀ a, f a ∈ s \ F.biUnion id ∧ ∃ v ∈ a.val, r v (f a) := by
  classical
  let N (a : F) := (s \ F.biUnion id).filter (fun y => ∃ v ∈ a.val, r v y)
  suffices ∀ J : Finset F, J.card ≤ (J.biUnion N).card by
    obtain ⟨f,hi,hf⟩ := (all_card_le_biUnion_card_iff_exists_injective N).mp this
    exact ⟨f,hi,fun a => mem_filter.mp (hf a)⟩
  intro J
  let G := J.image Subtype.val
  have hg : G ⊆ F := image_subset_iff.mpr fun a _ => a.property
  have hk := h.subset hg
  let t := s \ (G.biUnion id ∪ J.biUnion N)
  have hh : islandCost G + t.card ≤ s.card := by
    apply hs.pad hr hk sdiff_subset
    intro x hx y hy
    obtain ⟨hy₁,hy₂⟩ := mem_sdiff.mp hy
    refine ⟨fun he => hy₂ (mem_union_left _ (he ▸ hx)),fun he => ?_⟩
    obtain ⟨a,ha,hx⟩ := mem_biUnion.mp hx
    have hv : y ∉ F.biUnion id := by
      intro hh
      obtain ⟨b,hb,hyb⟩ := mem_biUnion.mp hh
      by_cases hab : a = b
      · exact hy₂ (mem_union_left _ (mem_biUnion.mpr ⟨b,hab ▸ ha,hyb⟩))
      exact (h.apart a (hg ha) b hb hab x hx y hyb).2 he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact hy₂ (mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨hy₁,hv⟩,x,hx,he⟩⟩))
  have hu := card_le_card (show s ⊆ t ∪ (G.biUnion id ∪ J.biUnion N) by
    intro x hx; simp [t,hx])
  have := card_union_le t (G.biUnion id ∪ J.biUnion N)
  have := card_union_le (G.biUnion id) (J.biUnion N)
  have hcard : G.card = J.card := card_image_of_injective _ Subtype.val_injective
  rw [hk.cost,hcard] at hh
  omega

theorem Room.tight (hs : Room r s) (hne : s.Nonempty) :
    ∃ F, Islands r s F ∧ islandCost F = s.card ∧
      ∀ G, Islands r s G → islandCost G = s.card → G.card ≤ F.card := by
  classical
  let A := s.powerset.powerset.filter (fun F => Islands r s F ∧ islandCost F = s.card)
  have memA (F) : F ∈ A ↔ Islands r s F ∧ islandCost F = s.card := by
    unfold A
    rw [mem_filter]
    exact and_iff_right_of_imp fun h => mem_powerset.mpr fun a ha => mem_powerset.mpr (h.1.sub a ha)
  have ha : A.Nonempty := by
    obtain ⟨a,ha,ho,he⟩ := odd_part hne
    have hi : Islands r s {a} := Islands.one ha ho
    exact ⟨{a},(memA _).mpr ⟨hi,le_antisymm (hs _ hi) (by simpa [islandCost] using he)⟩⟩
  obtain ⟨F,hf,hmax⟩ := exists_max_image A card ha
  exact ⟨F,((memA _).mp hf).1,((memA _).mp hf).2,
    fun G hg he => hmax G ((memA _).mpr ⟨hg,he⟩)⟩

/-- In a largest tight family, removal of one vertex from a member
leaves enough vertices for all its independent odd sets. -/
theorem Room.erase (hs : Room r s) (hr : ∀ ⦃x y⦄, r x y → r y x)
    (h : Islands r s F) (he : islandCost F = s.card)
    (hm : ∀ G, Islands r s G → islandCost G = s.card → G.card ≤ F.card)
    (ha : a ∈ F) {v : V} (hv : v ∈ a) : Room r (a.erase v) := by
  intro G hg
  by_contra! hbad
  have hs₁ : islandCost G ≤ (a.erase v).card + G.card := by
    rw [hg.cost]
    exact Nat.add_le_add_right (card_le_card hg.cover) _
  have h₁ := h.odd a ha
  have h₂ := hg.even
  have h₃ := card_erase_of_mem hv
  have h₄ := card_pos.mpr (show a.Nonempty from ⟨v,hv⟩)
  have hk := h.subset (erase_subset a F)
  have sep : ∀ x ∈ (F.erase a).biUnion id, ∀ y ∈ G.biUnion id, x ≠ y ∧ ¬r x y := by
    intro x hx y hy
    obtain ⟨b,hb,hxb⟩ := mem_biUnion.mp hx
    obtain ⟨hne,hb⟩ := mem_erase.mp hb
    exact h.apart b hb a ha hne x hxb y (mem_of_mem_erase (hg.cover hy))
  obtain ⟨hu,hd⟩ := hk.merge hg sep hr
  have hsub : a.erase v ⊆ s := (erase_subset _ _).trans (h.sub _ ha)
  have hj := hu.mono (union_subset (Subset.refl s) hsub)
  have hsum : islandCost (F.erase a ∪ G) = islandCost (F.erase a) + islandCost G :=
    sum_union hd
  have hsum' : islandCost (F.erase a) + (a.card + 1) = islandCost F :=
    sum_erase_add _ _ ha
  have hh := hs _ hj
  have hmax := hm _ hj (by omega)
  rw [card_union_of_disjoint hd, card_erase_of_mem ha] at hmax
  omega

end
end RailBridge.SixBlock
