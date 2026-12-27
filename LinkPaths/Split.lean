import LinkPaths.Exchange
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max

/-!
# Split a color class of prescribed marks

A connected spanning partition can realize each refinement of
its partition of the marked edges. Use an empty color on the marks
as the target of a multiple exchange.
-/

namespace RailBridge.Precolor
open Finset
noncomputable section

variable {V E I : Type} [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {M : Finset E} {p z : E → I}

/-- If the current partition respects all prescribed equalities,
it can also realize all prescribed distinctions. -/
theorem refine_marks (hp : ∀ i, Connected g (univ.filter fun e => p e = i))
    (h : ∀ e ∈ M, ∀ f ∈ M, z e = z f → p e = p f) :
    ∃ q : E → I, (∀ i, Connected g (univ.filter fun e => q e = i)) ∧
      ∀ e ∈ M, q e = z e := by
  classical
  have hr (i : I) : ∃ a, ∀ e ∈ M, z e = i → p e = a := by
    by_cases he : ∃ f ∈ M, z f = i
    · obtain ⟨f,hf,rfl⟩ := he
      exact ⟨p f,fun e he => h e he f hf⟩
    exact ⟨i,fun e hu hv => (he ⟨e,hu,hv⟩).elim⟩
  choose r hr using hr
  let S := univ.filter fun a : I → I => ∃ q : E → I,
    (∀ i, Connected g (univ.filter fun e => q e = i)) ∧ ∀ e ∈ M, q e = a (z e)
  obtain ⟨a,ha,hm⟩ := exists_max_image S (fun a => (univ.image a).card)
    ⟨r,mem_filter.mpr ⟨mem_univ _,p,hp,fun e he => hr _ _ he rfl⟩⟩
  obtain ⟨q,hq,hz⟩ := (mem_filter.mp ha).2
  have hi : Function.Injective a := by
    by_contra hn
    obtain ⟨x,y,hxy,hne⟩ := Function.not_injective_iff.mp hn
    obtain ⟨t,ht⟩ : ∃ t, ∀ i, a i ≠ t := by
      simpa [Function.Surjective] using mt ((Finite.injective_iff_surjective (f := a)).mpr) hn
    obtain ⟨b,hb,h₁,_,h₂⟩ := exchange hq (ht x) (M.filter fun e => z e = x)
    let d (i) := if i = x then t else a i
    have hd : d ∈ S := by
      refine mem_filter.mpr ⟨mem_univ _,b,hb,?_⟩
      intro e he
      by_cases hu : a (z e) = a x
      · rw [h₁ e ((hz e he).trans hu)]
        simp [d,he,hu]
      have hv : z e ≠ x := fun h => hu (congrArg a h)
      rw [h₂ e ((hz e he).trans_ne hu) ((hz e he).trans_ne (ht _)),hz _ he]
      simp [d,hv]
    apply (not_lt_of_ge (hm _ hd))
    apply card_lt_card
    refine ⟨?_,fun h => ?_⟩
    · intro i hu
      obtain ⟨j,_,rfl⟩ := mem_image.mp hu
      by_cases he : j = x
      · exact mem_image.mpr ⟨y,mem_univ _,by simp [d,hne.symm,he,hxy]⟩
      exact mem_image.mpr ⟨j,mem_univ _,by simp [d,he]⟩
    obtain ⟨i,_,hi⟩ := mem_image.mp (h (mem_image_of_mem d (mem_univ x)))
    exact ht i (by simpa [d] using hi)
  let u := Equiv.ofBijective a ⟨hi,Finite.surjective_of_injective hi⟩
  refine ⟨u.symm ∘ q,?_,fun e he => u.symm_apply_eq.mpr (hz _ he)⟩
  intro i
  convert hq (u i) using 1
  ext e
  simp [Equiv.symm_apply_eq]

#print axioms refine_marks

/-- The two marks can have the same color in a connected partition. -/
def Together (g : E → V × V) (I : Type) [DecidableEq I] (x y : E) : Prop :=
  ∃ q : E → I, (∀ i, Connected g (univ.filter fun e => q e = i)) ∧ q x = q y

omit [Fintype I] in
theorem Together.third {x y : E} (h : Together g I x y) (hx : x ≠ y) (z : E) :
    Together g I x z ∨ Together g I y z := by
  obtain ⟨q,hq,he⟩ := h
  by_cases hn : q x = q z
  · exact .inl ⟨q,hq,hn⟩
  obtain ⟨b,hb,h₁,h₂,_⟩ := exchange hq hn {x}
  rcases h₂ z rfl with hz|hz
  · exact .inr ⟨b,hb,by simpa [hx.symm,hz] using h₁ y he.symm⟩
  exact .inl ⟨b,hb,by simpa [hz] using h₁ x rfl⟩

/-- On k+1 marks, split the marks into two nonempty parts.
Each pair across the split can have a common color. -/
theorem repeat_split (hp : ∀ i, Connected g (univ.filter fun e => p e = i))
    (hm : M.card = Fintype.card I + 1) :
    ∃ A B : Finset E, A ∪ B = M ∧ Disjoint A B ∧
      A.card ≤ Fintype.card I ∧ B.card ≤ Fintype.card I ∧
      ∀ a ∈ A, ∀ b ∈ B, Together g I a b := by
  classical
  have hlt : (univ : Finset I).card < M.card := by simp [hm]
  obtain ⟨x,hx,y,hy,hne,hxy⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to hlt (fun e _ => mem_univ (p e))
  let B := M.filter fun e => x ≠ e ∧ Together g I x e
  have hb : y ∈ B := mem_filter.mpr ⟨hy,hne,p,hp,hxy⟩
  have ha : x ∈ M \ B := mem_sdiff.mpr ⟨hx,by simp [B]⟩
  have hs : B ⊆ M := filter_subset _ _
  refine ⟨M \ B,B,sdiff_union_of_subset hs,sdiff_disjoint,?_,?_,?_⟩
  · have := card_sdiff_add_card_eq_card hs
    have := card_pos.mpr (show B.Nonempty from ⟨y,hb⟩)
    omega
  · have := card_sdiff_add_card_eq_card hs
    have := card_pos.mpr (show (M \ B).Nonempty from ⟨x,ha⟩)
    omega
  intro a hu b hv
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
  obtain ⟨_,hne,ht⟩ := mem_filter.mp hv
  by_cases he : x = a
  · rwa [← he]
  obtain ⟨q,hq,h⟩ := (ht.third hne a).resolve_left (fun h =>
    hn (mem_filter.mpr ⟨hu,he,h⟩))
  exact ⟨q,hq,h.symm⟩

variable {A B : Finset E}

/-- Each coloring that separates each part and uses all colors
extends to connected spanning classes. -/
theorem repeat_extend (hd : Disjoint A B)
    (hm : (A ∪ B).card = Fintype.card I + 1)
    (ht : ∀ a ∈ A, ∀ b ∈ B, Together g I a b)
    (ha : Set.InjOn z A) (hb : Set.InjOn z B) (hs : (A ∪ B).image z = univ) :
    ∃ q : E → I, (∀ i, Connected g (univ.filter fun e => q e = i)) ∧
      ∀ e ∈ A ∪ B, q e = z e := by
  have hc := card_union_add_card_inter (A.image z) (B.image z)
  rw [← image_union,hs,card_univ,card_image_of_injOn ha,card_image_of_injOn hb] at hc
  rw [card_union_of_disjoint hd] at hm
  obtain ⟨i,hi⟩ := card_eq_one.mp (show (A.image z ∩ B.image z).card = 1 by omega)
  obtain ⟨hu,hv⟩ := mem_inter.mp (hi.symm ▸ mem_singleton_self i :
    i ∈ A.image z ∩ B.image z)
  obtain ⟨a,ha',ra⟩ := mem_image.mp hu
  obtain ⟨b,hb',rb⟩ := mem_image.mp hv
  obtain ⟨p,hp,he⟩ := ht a ha' b hb'
  have cross (e) (hu : e ∈ A) (f) (hv : f ∈ B) (h : z e = z f) :
      p e = p f := by
    have h' : z e ∈ A.image z ∩ B.image z :=
      mem_inter.mpr ⟨mem_image_of_mem _ hu,h.symm ▸ mem_image_of_mem z hv⟩
    rw [hi,mem_singleton] at h'
    rw [ha hu ha' (h'.trans ra.symm),hb hv hb' (h.symm.trans (h'.trans rb.symm)),he]
  apply refine_marks hp
  intro e hu f hv h
  rcases mem_union.mp hu with hu|hu <;> rcases mem_union.mp hv with hv|hv
  · rw [ha hu hv h]
  · exact cross _ hu _ hv h
  · exact (cross _ hv _ hu h.symm).symm
  rw [hb hu hv h]

#print axioms repeat_split
#print axioms repeat_extend

end
end RailBridge.Precolor
