import BoundaryPrices.Triples

/-!
# Internal cuts of size three

The two triples of ports can exclude all splits at cuts of minimum size three.
-/

namespace RailBridge.ShorePrice
open Finset Paired Uniform Interface
open scoped Matrix
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {S X Y : Finset V} {T U : Finset E}

/-- Each proper nonempty part of the shore has three or more internal exits. -/
def ThreeInside (g : E → V × V) (S : Finset V) : Prop :=
  ∀ X : Finset V, X ⊆ S → X.Nonempty → (S \ X).Nonempty → 3 ≤ (across g S X).card

/-- A cut of size three cannot divide the four majority ends into two pairs. -/
structure Triples (g : E → V × V) (S : Finset V) (T U : Finset E) : Prop where
  left : T.card = 3
  right : U.card = 3
  disjoint : Disjoint T U
  total : T ∪ U = border g S
  avoids : ∀ X ⊆ S, (across g S X).card = 3 →
    ∀ i ∈ T ∪ U, (major T U i ∩ border g X).card ≠ 2

private theorem two_inside (h3 : ThreeInside g S) (hx : X ⊆ S)
    (he : (across g S X).card = 3) (h1 : (X ∩ Y).Nonempty) (h2 : (X \ Y).Nonempty) :
    2 ≤ (across g X Y).card := by
  have h1' := h3 (X ∩ Y) (Subset.trans inter_subset_left hx) h1
    (h2.mono (by intro a; simp only [mem_sdiff,mem_inter]; exact fun h =>
      ⟨hx h.1,fun t => h.2 t.2⟩))
  have h2' := h3 (X \ Y) (Subset.trans sdiff_subset hx) h2
    (h1.mono (by intro a; simp only [mem_sdiff,mem_inter]; exact fun h =>
      ⟨hx h.1,fun t => t.2 h.2⟩))
  have ha : across g S (X ∩ Y) ∪ across g S (X \ Y) ⊆ across g S X ∪ across g X Y := by
    intro e
    simp only [mem_union,mem_across,mem_inter,mem_sdiff]
    tauto
  have hb : across g S (X ∩ Y) ∩ across g S (X \ Y) ⊆ across g X Y := by
    intro e
    simp only [mem_across,mem_inter,mem_sdiff]
    tauto
  have h := (card_le_card ha).trans (card_union_le _ _)
  have h' := card_le_card hb
  have hc := card_union_add_card_inter (across g S (X ∩ Y)) (across g S (X \ Y))
  omega

/-- Two internal cuts of size three cannot cross. -/
theorem ThreeInside.noncrossing (h3 : ThreeInside g S)
    (hx : X ⊆ S) (he : (across g S X).card = 3) (hf : (across g S Y).card = 3)
    (h1 : (X ∩ Y).Nonempty) (h2 : (X \ Y).Nonempty)
    (h3' : ((S \ X) ∩ Y).Nonempty) (h4 : ((S \ X) \ Y).Nonempty) : False := by
  have hl := two_inside h3 hx he h1 h2
  have hr := two_inside h3 (sdiff_subset : S \ X ⊆ S) (by rwa [across_flip]) h3' h4
  have hd : Disjoint (across g X Y) (across g (S \ X) Y) :=
    disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp (mem_across.mp hb).1).2 (mem_across.mp ha).1
  have hsub : across g X Y ∪ across g (S \ X) Y ⊆ across g S Y := by
    intro e he
    rcases mem_union.mp he with he|he
    · obtain ⟨h1,h2,h3⟩ := mem_across.mp he
      exact mem_across.mpr ⟨hx h1,hx h2,h3⟩
    obtain ⟨h1,h2,h3⟩ := mem_across.mp he
    exact mem_across.mpr ⟨(mem_sdiff.mp h1).1,(mem_sdiff.mp h2).1,h3⟩
  have hs := card_le_card hsub
  rw [card_union_of_disjoint hd] at hs
  omega

#print axioms ThreeInside.noncrossing

omit [DecidableEq E] in
theorem port_side {e : E} (he : e ∈ border g S) (hx : X ⊆ S) :
    port g S e ∈ X ↔ e ∈ border g X := by
  have ha : (g e).1 ∈ X → (g e).1 ∈ S := fun h => hx h
  have hb : (g e).2 ∈ X → (g e).2 ∈ S := fun h => hx h
  rw [mem_border] at he ⊢
  unfold port
  split_ifs <;> tauto

private theorem meets (hx : X ⊆ S) (hy : Y ⊆ S) (hT : T = border g S ∩ border g X)
    (h1 : 0 < (T ∩ border g Y).card) (h2 : (T ∩ border g Y).card < T.card) :
    (X ∩ Y).Nonempty ∧ (X \ Y).Nonempty := by
  have hs (e) (he : e ∈ T) : e ∈ border g S ∧ port g S e ∈ X := by
    rw [hT] at he
    have hh := mem_inter.mp he
    exact ⟨hh.1,(port_side hh.1 hx).mpr hh.2⟩
  obtain ⟨e,he⟩ := card_pos.mp h1
  obtain ⟨ht,hb⟩ := mem_inter.mp he
  have hsd := card_sdiff_add_card_inter T (border g Y)
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (T \ border g Y).card by omega)
  obtain ⟨hk',hn⟩ := mem_sdiff.mp hk
  exact ⟨⟨port g S e,mem_inter.mpr ⟨(hs e ht).2,(port_side (hs e ht).1 hy).mpr hb⟩⟩,
    ⟨port g S k,mem_sdiff.mpr ⟨(hs k hk').2,mt (port_side (hs k hk').1 hy).mp hn⟩⟩⟩

theorem major_three (he : EvenState g univ) (ht : T.card = 3) (hu : U.card = 3)
    (hd : Disjoint T U) (hs : T ∪ U = border g S) (hx : X ⊆ S)
    (ha : (across g S X).card = 3) {i : E} (hi : i ∈ T ∪ U)
    (hm : (major T U i ∩ border g X).card = 2) :
    (border g S ∩ border g X).card = 3 ∧
    0 < (T ∩ border g X).card ∧ (T ∩ border g X).card < T.card ∧
    0 < (U ∩ border g X).card ∧ (U ∩ border g X).card < U.card := by
  have hp := even_border he X
  rw [border_decomp hx,ha,even_iff_two_dvd] at hp
  have hc : (border g S ∩ border g X).card =
      (T ∩ border g X).card + (U ∩ border g X).card := by
    rw [← hs,union_inter_distrib_right,card_union_of_disjoint
      (hd.mono inter_subset_left inter_subset_left)]
  have hm' : major T U i ⊆ border g S := hs ▸ major_subset hi
  have hs' : (border g S).card = 6 := by rw [← hs,card_union_of_disjoint hd,ht,hu]
  have hmc := major_card ht hu hd i
  have hlow := card_le_card (inter_subset_inter hm' (Subset.refl (border g X)))
  have hhigh := card_le_card (sdiff_subset_sdiff hm' (Subset.refl (border g X)))
  have h1 := card_sdiff_add_card_inter (major T U i) (border g X)
  have h2 := card_sdiff_add_card_inter (border g S) (border g X)
  have h3 : (border g S ∩ border g X).card = 3 := by omega
  refine ⟨h3,?_⟩
  by_cases hiT : i ∈ T
  · have hin := disjoint_left.mp hd hiT
    rw [major,if_pos hiT] at hm
    by_cases hb : i ∈ border g X
    · rw [insert_inter_of_mem hb,card_insert_of_not_mem (by simp [hin])] at hm
      omega
    rw [insert_inter_of_not_mem hb] at hm
    omega
  rw [major,if_neg hiT] at hm
  by_cases hb : i ∈ border g X
  · rw [insert_inter_of_mem hb,card_insert_of_not_mem (by simp [hiT])] at hm
    omega
  rw [insert_inter_of_not_mem hb] at hm
  omega

/-- Use the port partition of a balanced three-edge cut if one exists.
Otherwise any two triples suffice. -/
theorem ThreeInside.triples (h3 : ThreeInside g S) (he : EvenState g univ)
    (h6 : (border g S).card = 6) : ∃ T U, Triples g S T U := by
  let P (X : Finset V) :=
    X ⊆ S ∧ (across g S X).card = 3 ∧ (border g S ∩ border g X).card = 3
  obtain ⟨T,hT,ht,hpick⟩ : ∃ T ⊆ border g S, T.card = 3 ∧
      ((∃ X, P X) → ∃ X, P X ∧ T = border g S ∩ border g X) := by
    by_cases h : ∃ X, P X
    · obtain ⟨X,hx⟩ := h
      exact ⟨_,inter_subset_left,hx.2.2,fun _ => ⟨X,hx,rfl⟩⟩
    obtain ⟨T,hT,ht⟩ := exists_subset_card_eq (show 3 ≤ (border g S).card by omega)
    exact ⟨T,hT,ht,fun hx => False.elim (h hx)⟩
  let U := border g S \ T
  have hu : U.card = 3 := by unfold U; rw [card_sdiff hT,h6,ht]
  have hd : Disjoint T U := disjoint_left.mpr fun _ ht hu => (mem_sdiff.mp hu).2 ht
  have hs : T ∪ U = border g S := union_sdiff_of_subset hT
  refine ⟨T,U,ht,hu,hd,hs,?_⟩
  intro Y hy hf i hi hm
  obtain ⟨hbal,h1,h2,h3',h4⟩ := major_three he ht hu hd hs hy hf hi hm
  obtain ⟨X,⟨hx,ha,_⟩,heq⟩ := hpick ⟨Y,hy,hf,hbal⟩
  have hue : U = border g S ∩ border g (S \ X) := by
    unfold U
    rw [heq]
    ext k
    by_cases hk : k ∈ border g S
    · have hp := (port_side hk (Subset.refl S)).mpr hk
      simp only [mem_sdiff,mem_inter,hk,true_and,← port_side hk hx,
        ← port_side hk (sdiff_subset : S \ X ⊆ S),hp]
    simp [hk]
  obtain ⟨hl,hr⟩ := meets hx hy heq h1 h2
  obtain ⟨hl',hr'⟩ := meets sdiff_subset hy hue h3' h4
  exact h3.noncrossing hx ha hf hl hr hl' hr'

#print axioms ThreeInside.triples

end
end RailBridge.ShorePrice
