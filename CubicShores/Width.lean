import CubicShores.Close

/-!
# The minimum cut of a closure

A cut of size two through the new edge gives two cuts of size three in
the initial graph. On a brace each can isolate only one vertex.
-/

namespace CubicShores
open Finset

variable {E : Type} [DecidableEq E] {A : Finset E} {p q : E → Finset E}
    {X Y U W : Finset E}

variable {B : Finset E}

theorem other_inside (h : B \ X ⊆ U) : B \ U ⊆ X := by
  intro e he
  exact Classical.byContradiction fun hn =>
    (mem_sdiff.mp he).2 (h (mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,hn⟩))

theorem Frame.fragment (hf : Frame A p q X Y B) (h : Cubic A p q)
    (hu : Side B (cap B p X) U) (hw : Side B (cap B q Y) W)
    (hs : B \ X ⊆ U) (ht : W ⊆ Y)
    (hx : X ≠ B) (hy : Y ≠ B) (hn : width U W < 3) :
    (X ∩ U).card + W.card ≤ 3 := by
  obtain ⟨⟨d,hd⟩,hb,_⟩ := hf.joint hx hy
  obtain ⟨hdB,hd'⟩ := mem_sdiff.mp hd
  have hdx : d ∉ X := fun hd => hd' (mem_union_left _ hd)
  have hdy : d ∉ Y := fun hd => hd' (mem_union_right _ hd)
  have hdU := hs (mem_sdiff.mpr ⟨hdB,hdx⟩)
  have hdW : d ∉ W := fun hd => hdy (ht hd)
  have hs' : U \ X = B \ X :=
    Subset.antisymm (sdiff_subset_sdiff hu.sub (Subset.refl _))
      (fun _ ha => mem_sdiff.mpr ⟨hs ha,(mem_sdiff.mp ha).2⟩)
  have hp : (U \ X).card = 3 := hs'.symm ▸ hf.cx.resolve_left hx
  have hne : W.Nonempty := by
    by_contra hh
    have hle := card_le_card (sdiff_subset (s := U) (t := X))
    rw [not_nonempty_iff_eq_empty.mp hh] at hn
    simp [width] at hn
    omega
  have hw' : W ≠ A := fun he => hdW (he.symm ▸ hf.sub hdB)
  have hmin := h.cut (hf.x.part hu) (hf.y.lift hw ht) ⟨Or.inr hne, Or.inr hw'⟩
  have hchange : insert d ((U ∩ W) \ X) ⊆ U \ X := by
    refine insert_subset (mem_sdiff.mpr ⟨hdU,hdx⟩) ?_
    exact sdiff_subset_sdiff inter_subset_left (Subset.refl _)
  have hle := card_le_card hchange
  rw [card_insert_of_not_mem (fun hd => hdW (mem_inter.mp (mem_sdiff.mp hd).1).2)] at hle
  have hk := (side_count X (U ∩ W)).2
  have hsize := (side_count X U).2
  have hu₁ := width_eq U W
  have hu₂ := width_eq (X ∩ U) W
  rw [inter_assoc] at hu₂
  have h₃ : width (X ∩ U) W = 3 := by omega
  have hroom : 3 < (A \ (X ∩ U)).card + (A \ W).card := by
    have h₁ := card_le_card (sdiff_subset_sdiff (Subset.refl A)
      (inter_subset_left (s₁ := X) (s₂ := U)))
    have h₂ := card_le_card (sdiff_subset_sdiff (Subset.refl A) ht)
    have hr := hf.room
    omega
  by_contra! hf'
  exact hb _ _ ⟨hf.x.part hu,hf.y.lift hw ht,h₃,hf',hroom⟩

theorem Frame.split (hf : Frame A p q X Y B) (h : Cubic A p q)
    (hu : Side B (cap B p X) U) (hw : Side B (cap B q Y) W)
    (hu' : ¬U ⊆ X) (hw' : ¬B \ Y ⊆ W) :
    3 ≤ width U W := by
  have hs := hu.inside.resolve_left hu'
  have ht := hw.inside.resolve_right hw'
  have hx : X ≠ B := fun he => hu' (he.symm ▸ hu.sub)
  have hy : Y ≠ B := by
    intro he
    apply hw'
    rw [he,sdiff_self]
    exact empty_subset _
  by_contra! hn
  have hi := hf.fragment h hu hw hs ht hx hy hn
  have ha := hu.compl (hf.x.close h.left hf.xs hf.cx)
  have hb := hw.compl (hf.y.close h.right hf.ys hf.cy)
  have hs' : B \ Y ⊆ B \ W := sdiff_subset_sdiff (Subset.refl _) ht
  have ht' : B \ U ⊆ X := other_inside hs
  have hj := hf.symm.fragment h.symm hb ha hs' ht' hy hx (by
    rwa [width_comm,width_opp hu.sub hw.sub])
  have he : Y ∩ (B \ W) = Y \ W := by
    ext e
    simp only [mem_sdiff,mem_inter]
    exact ⟨fun g => ⟨g.1,g.2.2⟩,fun g => ⟨g.1,hf.ys g.1,g.2⟩⟩
  have he' : B \ U = X \ U :=
    Subset.antisymm (fun _ hh => mem_sdiff.mpr ⟨ht' hh,(mem_sdiff.mp hh).2⟩)
      (sdiff_subset_sdiff hf.xs (Subset.refl _))
  rw [he,he'] at hj
  have h₁ := card_sdiff_add_card_eq_card ht
  have h₂ := card_sdiff_add_card_inter X U
  have h₃ := (hf.joint hx hy).2.2
  omega

/-- The closed graph has minimum cut three. -/
theorem Frame.cubic (hf : Frame A p q X Y B) (h : Cubic A p q) :
    Cubic B (cap B p X) (cap B q Y) := by
  have hl := hf.x.close h.left hf.xs hf.cx
  have hr := hf.y.close h.right hf.ys hf.cy
  refine ⟨hl,hr,?_⟩
  intro U W hu hw hp
  by_cases hu' : U ⊆ X
  · by_cases hw' : W ⊆ Y
    · exact hf.below h hu hw hp hu' hw'
    by_cases he : B \ X ⊆ U
    · rw [← width_opp hu.sub hw.sub]
      exact hf.below h (hu.compl hl) (hw.compl hr) (hp.compl hu.sub hw.sub)
        (other_inside he) (other_inside (hw.inside.resolve_left hw'))
    rw [width_comm]
    exact hf.symm.split h.symm hw hu hw' he
  by_cases he : B \ Y ⊆ W
  · rw [← width_opp hu.sub hw.sub]
    exact hf.below h (hu.compl hl) (hw.compl hr) (hp.compl hu.sub hw.sub)
      (other_inside (hu.inside.resolve_left hu')) (other_inside he)
  exact hf.split h hu hw hu' he

#print axioms Frame.cubic

end CubicShores
