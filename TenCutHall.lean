import TenCutSlots

/-!
# The Hall bound for all children at once

Group the children where all slots are available. The ordinary
orientation bound pays for the internal edges of their union.
A failure must use all five incoming edges at the parent. Exactly
one child can then have positive slack.
-/

namespace RailBridge.Paired.Ten
open Finset
noncomputable section

open Uniform

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {z : V → Bool} {r : V} {C X A : Finset V} {F T : Finset E}

theorem ordinary_count (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hw : CutBound g) (ht : T ⊆ border g C) (hc : T = ∅ ∨ Large g C ∧ T.card = 5)
    (P : Finpartition C)
    (hf : F ⊆ inside g C ∪ T) (u : Finset V → ℕ)
    (hu : ∀ X ∈ P.parts, u X = 2 * X.card ∨ (F ∩ contacts g X).card ≤ u X) :
    F.card ≤ ∑ X ∈ P.parts, u X := by
  let H := P.parts.filter fun X => u X = 2 * X.card
  have hp : H ⊆ P.parts := filter_subset _ _
  let A := H.biUnion id
  have ha : A ⊆ C := by
    intro v hv
    obtain ⟨X,hx,hh⟩ := mem_biUnion.mp hv
    exact P.subset (hp hx) hh
  have hall : 2 * A.card = ∑ X ∈ H, u X := by
    have hd : (H : Set (Finset V)).PairwiseDisjoint id :=
      fun _ hx _ hy h => P.disjoint (hp hx) (hp hy) h
    rw [show A.card = ∑ X ∈ H, X.card from card_biUnion hd,mul_sum]
    exact sum_congr rfl fun X hx => (mem_filter.mp hx).2.symm
  let B := (P.parts \ H).biUnion fun X => F ∩ contacts g X
  have hB : B.card ≤ ∑ X ∈ P.parts \ H, u X := by
    apply card_biUnion_le.trans
    refine sum_le_sum fun X hx => ?_
    obtain ⟨hp',hn⟩ := mem_sdiff.mp hx
    exact (hu X hp').resolve_left fun h => hn (mem_filter.mpr ⟨hp',h⟩)
  have hsub : F ⊆ B ∪ (inside g A ∪ (T ∩ border g A)) := by
    intro e he
    by_cases hb : e ∈ B
    · exact mem_union_left _ hb
    have hh (v) (hv : v ∈ C) (hs : e ∈ star g v) : v ∈ A := by
      obtain ⟨X,hx,hv'⟩ := P.exists_mem hv
      have : X ∈ H := by
        by_contra h
        exact hb (mem_biUnion.mpr ⟨X,mem_sdiff.mpr ⟨hx,h⟩,mem_inter.mpr
          ⟨he,mem_biUnion.mpr ⟨v,hv',hs⟩⟩⟩)
      exact mem_biUnion.mpr ⟨X,this,hv'⟩
    have h₁ : (g e).1 ∈ A ↔ (g e).1 ∈ C := ⟨fun h => ha h,fun h => hh _ h (star_left hl e)⟩
    have h₂ : (g e).2 ∈ A ↔ (g e).2 ∈ C := ⟨fun h => ha h,fun h => hh _ h (star_right hl e)⟩
    apply mem_union_right
    rcases mem_union.mp (hf he) with h|h
    · exact mem_union_left _ (by simpa only [mem_inside,h₁,h₂] using h)
    exact mem_union_right _ (mem_inter.mpr ⟨h,by simpa only [mem_border,h₁,h₂] using ht h⟩)
  rw [← sum_sdiff hp]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add hB ((card_union_le _ _).trans ((boundary_capacity ht hc hg hl hw ha).trans_eq hall))))

omit [Fintype V] in
theorem load_count (hl : ∀ e, (g e).1 ≠ (g e).2) (P : Finpartition C)
    (ht : T ⊆ border g C) (hf : F ⊆ inside g C ∪ T) :
    (∑ X ∈ P.parts, load g F X) + (F ∩ border g C).card = 2 * F.card := by
  have hc : F ∩ inside g C ∪ F ∩ border g C = F := by
    rw [← inter_union_distrib_left]
    exact inter_eq_left.mpr (hf.trans (union_subset_union Subset.rfl ht))
  have hd : Disjoint (F ∩ inside g C) (F ∩ border g C) :=
    (border_disjoint g C).mono inter_subset_right inter_subset_right
  have he := congrArg Finset.card hc
  rw [card_union_of_disjoint hd] at he
  have hsum : (∑ X ∈ P.parts, load g F X) = ∑ v ∈ C, (F ∩ star g v).card := by
    exact (sum_biUnion (f := fun v => (F ∩ star g v).card) P.disjoint).symm.trans
      (congrArg (fun S => ∑ v ∈ S, (F ∩ star g v).card) P.biUnion_parts)
  rw [hsum,CycleMidpoint.shore_degrees hl]
  omega

theorem hall_count (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hw : CutBound g) (hn : Nested g r) (hc : Allowed g z r C T)
    (P : Finpartition C) (hp : ∀ X ∈ P.parts, Child g z r X)
    (hf : F ⊆ inside g C ∪ T) :
    F.card ≤ ∑ X ∈ P.parts, used (accepts g z) F X := by
  by_contra! hbad
  have hslot (X) (h : X ∈ P.parts) := child_slots hg hl (hp X h) F
  obtain ⟨X,hx,hr,hgap,b,hport⟩ :
      ∃ X ∈ P.parts, Relevant g z r X ∧ load g F X + 3 ≤ 2 * used (accepts g z) F X ∧
        ∃ b, F ∩ border g X = ports g z X b := by
    by_contra h
    apply not_le.mpr hbad
    have hh : T = ∅ ∨ Large g C ∧ T.card = 5 := by
      rcases hc with h|h
      · exact .inl h.2
      exact .inr ⟨h.1.1,h.2.2.1⟩
    apply ordinary_count hg hl hw hc.subset hh P hf
    intro X hx
    rcases (hslot X hx).2.2 with h₁|h₁|h₁
    · exact .inl h₁
    · exact .inr h₁
    exact (h ⟨X,hx,h₁⟩).elim
  have hs : F ∩ border g C ⊆ T := by
    intro e he
    obtain ⟨he,hb⟩ := mem_inter.mp he
    exact (mem_union.mp (hf he)).resolve_left (fun hi => disjoint_left.mp (border_disjoint g C) hi hb)
  have ht : T.card ≤ 5 := by
    rcases hc with ⟨_,rfl⟩|h
    · simp
    exact h.2.2.1.le
  have hb := card_le_card hs
  have hd := load_count hl P hc.subset hf
  let R := P.parts.erase X
  have hrest (Y) (hy : Y ∈ R) : load g F Y ≤ 2 * used (accepts g z) F Y :=
    (hslot Y (mem_of_mem_erase hy)).1
  have hsum := sum_le_sum hrest
  have h₁ : (∑ Y ∈ R, load g F Y) + load g F X = ∑ Y ∈ P.parts, load g F Y :=
    sum_erase_add _ _ hx
  have h₂ : (∑ Y ∈ R, 2 * used (accepts g z) F Y) + 2 * used (accepts g z) F X =
      2 * ∑ Y ∈ P.parts, used (accepts g z) F Y := by
    rw [mul_sum]
    exact sum_erase_add _ _ hx
  have hall := (sum_eq_sum_iff_of_le hrest).mp (by omega)
  have hs' : F ∩ border g C = T := eq_of_subset_of_card_le hs (by omega)
  have hh : Relevant g z r C ∧ Mixed g z C T := by
    rcases hc with ⟨_,h⟩|h
    · rw [h,card_empty] at hb
      omega
    exact h
  apply no_single_conflict hl hn (P.subset hx) hh.1 (hs'.symm ▸ hh.2) hr hport
  intro v hv hv'
  obtain ⟨Y,hy,hv⟩ := P.exists_mem hv
  have he : Y ≠ X := by rintro rfl; exact hv' hv
  exact (hslot Y hy).2.1 (hall Y (mem_erase.mpr ⟨he,hy⟩)) v hv

#print axioms hall_count

end
end RailBridge.Paired.Ten
