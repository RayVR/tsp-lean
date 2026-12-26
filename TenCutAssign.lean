import TenCutHall
import Mathlib.Combinatorics.Hall.Finite

/-!
# Assign the heads to the children

The slots of distinct children are disjoint. Hall's theorem fills
all the slots. Internal edges must stay in their own child.
The reserved slots force two different port classes.
-/

namespace RailBridge.Paired.Ten
open Finset
noncomputable section

open Uniform

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {z : V → Bool} {r : V} {C X A : Finset V} {F T : Finset E}

variable {a : Finset V → ℕ → E → Prop}

omit [Fintype V] in
private theorem slot_assignment (P : Finpartition C)
    (hb : ∀ F ⊆ inside g C ∪ T, F.card ≤ ∑ X ∈ P.parts, used a F X) :
    ∃ f : E → (Σ _ : Finset V, ℕ), Set.InjOn f (↑(inside g C ∪ T) : Set E) ∧
      ∀ e ∈ inside g C ∪ T, (f e).1 ∈ P.parts ∧ (f e).2 < 2 * (f e).1.card ∧
        a (f e).1 (f e).2 e := by
  classical
  let W := inside g C ∪ T
  let N (e : ↥W) : Finset (Σ _ : Finset V, ℕ) :=
    P.parts.sigma fun X => slots a {e.val} X
  have hall (S : Finset ↥W) : S.card ≤ (S.biUnion N).card := by
    let F := S.image Subtype.val
    have hh : F ⊆ W := by
      intro e he
      obtain ⟨x,_,rfl⟩ := mem_image.mp he
      exact x.2
    have he : P.parts.sigma (slots a F) ⊆ S.biUnion N := by
      rintro ⟨X,i⟩ h
      obtain ⟨hx,hi⟩ := mem_sigma.mp h
      obtain ⟨hi,e,he,ha⟩ := in_slots.mp hi
      obtain ⟨x,hx',rfl⟩ := mem_image.mp he
      exact mem_biUnion.mpr ⟨x,hx',mem_sigma.mpr ⟨hx,in_slots.mpr
        ⟨hi,x.val,mem_singleton_self _,ha⟩⟩⟩
    have hu : S.card = F.card := (card_image_of_injective S Subtype.val_injective).symm
    rw [hu]
    apply (hb F hh).trans
    exact (card_sigma _ _).symm.le.trans (card_le_card he)
  obtain ⟨a,hi,ha⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  let f (e : E) := if h : e ∈ W then a ⟨e,h⟩ else ⟨∅,0⟩
  have he (e) (h : e ∈ W) : f e = a ⟨e,h⟩ := dif_pos h
  refine ⟨f,?_,?_⟩
  · intro e he' e' he'' h
    rw [he e he',he e' he''] at h
    exact congrArg Subtype.val (hi h)
  intro e h
  rw [he e h]
  obtain ⟨hx,ht⟩ := mem_sigma.mp (ha ⟨e,h⟩)
  exact ⟨hx,by simpa only [in_slots,mem_singleton,exists_eq_left] using ht⟩

omit [Fintype V] in
theorem assign_slots (P : Finpartition C)
    (hn : (inside g C ∪ T).card = 2 * C.card)
    (ha : ∀ X i e, a X i e → e ∈ contacts g X)
    (hb : ∀ F ⊆ inside g C ∪ T, F.card ≤ ∑ X ∈ P.parts, used a F X) :
    ∃ L : Finset V → Finset E, P.parts.biUnion L = inside g C ∪ T ∧
      (P.parts : Set (Finset V)).PairwiseDisjoint L ∧
      ∀ X ∈ P.parts, inside g X ⊆ L X ∧ L X ⊆ contacts g X ∧
        (L X).card = 2 * X.card ∧ ∀ F ⊆ L X, F.card ≤ used a F X := by
  obtain ⟨f,hi,hf⟩ := slot_assignment P hb
  let W := inside g C ∪ T
  let L (X : Finset V) := W.filter fun e => (f e).1 = X
  have hd : (P.parts : Set (Finset V)).PairwiseDisjoint L := by
    intro X _ Y _ h
    exact disjoint_left.mpr fun _ hx hy =>
      h ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  have hu : P.parts.biUnion L = W := by
    ext e
    refine ⟨fun h => ?_,fun h => mem_biUnion.mpr ⟨_,(hf e h).1,mem_filter.mpr ⟨h,rfl⟩⟩⟩
    obtain ⟨X,_,hh⟩ := mem_biUnion.mp h
    exact (mem_filter.mp hh).1
  have hL (X) (F : Finset E) (hs : F ⊆ L X) : F.card ≤ used a F X := by
    let n (e : E) := (f e).2
    have hinj : Set.InjOn n F := by
      intro e he e' he' hn
      obtain ⟨hw,hx⟩ := mem_filter.mp (hs he)
      obtain ⟨hw',hx'⟩ := mem_filter.mp (hs he')
      apply hi hw hw'
      exact Sigma.ext (hx.trans hx'.symm) (heq_of_eq hn)
    rw [← card_image_of_injOn hinj]
    apply card_le_card
    intro i h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    obtain ⟨hw,hx⟩ := mem_filter.mp (hs he)
    obtain ⟨_,hlt,ha⟩ := hf e hw
    rw [hx] at hlt ha
    exact in_slots.mpr ⟨hlt,e,he,ha⟩
  have hcard (X) (_ : X ∈ P.parts) : (L X).card ≤ 2 * X.card :=
    (hL X _ Subset.rfl).trans (used_le _ _ _)
  have hsum : ∑ X ∈ P.parts, (L X).card = ∑ X ∈ P.parts, 2 * X.card := by
    rw [← card_biUnion hd,hu,← mul_sum,P.sum_card_parts]
    exact hn
  refine ⟨L,hu,hd,?_⟩
  intro X hx
  have hx' := P.subset hx
  have he := (sum_eq_sum_iff_of_le hcard).mp hsum X hx
  have hsub : inside g X ⊆ L X := by
    intro e h
    obtain ⟨ha',hb'⟩ := mem_inside.mp h
    have hw : e ∈ W := mem_union_left _ (mem_inside.mpr ⟨hx' ha',hx' hb'⟩)
    obtain ⟨hy,_,h⟩ := hf e hw
    have ht := ha _ _ _ h
    apply mem_filter.mpr
    refine ⟨hw,?_⟩
    rcases (mem_contacts.mp ht).2 with h|h
    · exact P.eq_of_mem_parts hy hx h ha'
    exact P.eq_of_mem_parts hy hx h hb'
  have hs : L X ⊆ contacts g X := by
    intro e h
    obtain ⟨hw,hx⟩ := mem_filter.mp h
    exact hx ▸ ha _ _ _ (hf e hw).2.2
  exact ⟨hsub,hs,he,hL X⟩

omit [Fintype V] in
theorem assigned_count (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hsub : inside g X ⊆ F) (hs : F ⊆ contacts g X)
    (he : F.card = 2 * X.card) (hc : (border g X).card = 10) :
    (F ∩ border g X).card = 5 := by
  rw [contacts_eq hl] at hs
  have hu : inside g X ∪ F ∩ border g X = F := by
    exact Subset.antisymm (union_subset hsub inter_subset_left) fun e h =>
      (mem_union.mp (hs h)).elim (mem_union_left _) (fun hh => mem_union_right _ (mem_inter.mpr ⟨h,hh⟩))
  have hcount := congrArg Finset.card hu
  rw [card_union_of_disjoint ((border_disjoint g X).mono_right inter_subset_right)] at hcount
  have := paid_counts hg hl X
  omega

theorem assign_heads (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hw : CutBound g) (hn : Nested g r) (hc : Allowed g z r C T)
    (P : Finpartition C) (hp : ∀ X ∈ P.parts, Child g z r X) :
    ∃ L : Finset V → Finset E, P.parts.biUnion L = inside g C ∪ T ∧
      ∀ X ∈ P.parts, inside g X ⊆ L X ∧ L X ⊆ contacts g X ∧
        (L X).card = 2 * X.card ∧ (Relevant g z r X → Mixed g z X (L X ∩ border g X)) := by
  obtain ⟨L,hu,_,h⟩ := assign_slots P (hc.count hg hl) (a := accepts g z)
    (fun _ _ _ ha => ha.1) (fun _ hf => hall_count hg hl hw hn hc P hp hf)
  refine ⟨L,hu,fun X hx => ?_⟩
  obtain ⟨hsub,hs,he,hL⟩ := h X hx
  refine ⟨hsub,hs,he,fun hr => ⟨inter_subset_right,
    assigned_count hg hl hsub hs he hr.1.2.2,?_⟩⟩
  exact full_mixed hr (le_antisymm (used_le _ _ _) (he.symm.le.trans (hL _ Subset.rfl)))

#print axioms assign_heads

end
end RailBridge.Paired.Ten
