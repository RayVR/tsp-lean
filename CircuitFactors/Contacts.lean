import CycleMidpoint.Contacts
import CycleMidpoint.DenseSet
import PairSeparation

/-!
# An edge partition into circuits and its contact graph
-/

namespace RailBridge.Paired
open Finset CycleMidpoint Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {P : Finset (Finset E)}

/-- Extend disjoint circuits to a full partition without a change to a specified circuit. -/
theorem extend_circuits (hg : Quartic g)
    (hc : ∀ A ∈ P, Circuit g A) (hd : (P : Set (Finset E)).PairwiseDisjoint id) :
    ∃ Q : Finset (Finset E), P ⊆ Q ∧ (∀ A ∈ Q, Circuit g A) ∧
      (Q : Set (Finset E)).PairwiseDisjoint id ∧ Q.biUnion id = univ := by
  let S := univ.filter fun Q : Finset (Finset E) =>
    P ⊆ Q ∧ (∀ A ∈ Q, Circuit g A) ∧ (Q : Set (Finset E)).PairwiseDisjoint id
  obtain ⟨Q,hq,hm⟩ := exists_max_image S card
    ⟨P,mem_filter.mpr ⟨mem_univ _,Subset.rfl,hc,hd⟩⟩
  obtain ⟨hpq,hcQ,hdis⟩ := (mem_filter.mp hq).2
  refine ⟨Q,hpq,hcQ,hdis,?_⟩
  have he : EvenState g (Q.biUnion id) := by
    intro f
    rw [sum_biUnion hdis]
    exact sum_eq_zero fun A hA => (hcQ _ hA).even f
  by_contra hne
  have hpos : (univ \ Q.biUnion id).Nonempty :=
    sdiff_nonempty.mpr fun h => hne (Subset.antisymm (subset_univ _) h)
  obtain ⟨T,hsub,hT⟩ := contains_circuit hpos (rest_even (quartic_even hg) he (subset_univ _))
  have hpack : Packing g Q := ⟨fun _ ha => (hcQ _ ha).ne, fun _ ha => (hcQ _ ha).even,
    fun _ ha _ hb h => hdis ha hb h⟩
  obtain ⟨hbig,hsize⟩ := hpack.extend hT.ne hT.even (fun A hA =>
    (sdiff_disjoint.mono_right (subset_biUnion_of_mem id hA)).mono_left hsub)
  have hle : (insert T Q).card ≤ Q.card := by
    apply hm
    apply mem_filter.mpr
    refine ⟨mem_univ _,hpq.trans (subset_insert _ _),?_,
      fun _ ha _ hb h => hbig.separate ha hb h⟩
    intro A hA
    rcases mem_insert.mp hA with rfl|h
    · exact hT
    · exact hcQ _ h
  omega

#print axioms extend_circuits

/-- Exactly two circuits meet at each vertex of a quartic graph. -/
theorem contacts_of_partition (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hc : ∀ A ∈ P, Circuit g A)
    (hd : (P : Set (Finset E)).PairwiseDisjoint id) (hu : P.biUnion id = univ) :
    ∃ h : V → ↥P × ↥P, (∀ v, (h v).1 ≠ (h v).2) ∧
      (∀ C : ↥P, star h C = vertices g C.val) ∧
      ∀ v, (P.filter fun A => v ∈ vertices g A).card = 2 := by
  have hv (v : V) : (P.filter fun A => v ∈ vertices g A).card = 2 := by
    have hsum : ∑ A ∈ P, (A ∩ star g v).card = 4 := by
      have heq : P.biUnion (fun A => A ∩ star g v) = star g v := by
        ext e
        have hw : e ∈ P.biUnion id := by rw [hu]; exact mem_univ _
        obtain ⟨A,hA,he⟩ := mem_biUnion.mp hw
        exact ⟨fun h => by obtain ⟨_,_,hm⟩ := mem_biUnion.mp h; exact (mem_inter.mp hm).2,
          fun h => mem_biUnion.mpr ⟨A,hA,mem_inter.mpr ⟨he,h⟩⟩⟩
      have hdis : (P : Set (Finset E)).PairwiseDisjoint (fun A => A ∩ star g v) :=
        fun _ hA _ hB hn => (hd hA hB hn).mono inter_subset_left inter_subset_left
      rw [← card_biUnion hdis,heq,hg.degree]
    have hterm (A : Finset E) (ha : A ∈ P) : (A ∩ star g v).card =
        if v ∈ vertices g A then 2 else 0 := by
      split
      next h => exact (hc _ ha).degree hl h
      next h => exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp (mt (vertex_iff hl).mpr h))
    rw [sum_congr rfl hterm, ← sum_filter, sum_const,smul_eq_mul] at hsum
    omega
  have hchoice (v : V) : ∃ a b : ↥P, a ≠ b ∧
      ∀ C : ↥P, v ∈ vertices g C.val ↔ a = C ∨ b = C := by
    obtain ⟨A,B,hn,he⟩ := card_eq_two.mp (hv v)
    have ha : A ∈ P := (mem_filter.mp (he.symm ▸ mem_insert_self A {B} :
      A ∈ P.filter fun C => v ∈ vertices g C)).1
    have hb : B ∈ P := (mem_filter.mp (he.symm ▸ mem_insert_of_mem (mem_singleton_self B) :
      B ∈ P.filter fun C => v ∈ vertices g C)).1
    refine ⟨⟨A,ha⟩,⟨B,hb⟩,fun h => hn (congrArg Subtype.val h),?_⟩
    intro C
    have h := Finset.ext_iff.mp he C.val
    simpa only [mem_filter,C.property,true_and,mem_insert,mem_singleton,Subtype.ext_iff,
      eq_comm] using h
  choose a b hab hv' using hchoice
  let h (v : V) := (a v, b v)
  refine ⟨h,hab,?_,hv⟩
  intro C
  ext v
  exact (star_iff (g := h) hab).trans (hv' v C).symm

#print axioms contacts_of_partition

variable {h : V → ↥P × ↥P}

/-- Each contact cut counts just the connectors of a cut in the split graph. -/
theorem contacts_three (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hc : ∀ A ∈ P, Circuit g A)
    (hd : (P : Set (Finset E)).PairwiseDisjoint id) (hu : P.biUnion id = univ)
    (hx : ∀ v, (h v).1 ≠ (h v).2) (hs : ∀ C : ↥P, star h C = vertices g C.val)
    (f : ↥P → Bool) (hf : PathSubtour.Nonconstant f) : 3 ≤ boundary h f := by
  let M (v : V) := (h v).1.val ∩ star g v
  let p (w : V × Bool) := if w.2 then (h w.1).1 else (h w.1).2
  have hfirst (v : V) : v ∈ vertices g (h v).1.val := by
    rw [← hs,star_iff hx]
    exact .inl rfl
  have hM (v : V) : M v ⊆ star g v ∧ (M v).card = 2 :=
    ⟨inter_subset_right,(hc _ (h v).1.property).degree hl (hfirst v)⟩
  have hsurj (C : ↥P) : ∃ w, p w = C := by
    obtain ⟨e,he⟩ := (hc _ C.property).ne
    have hv := (ends_mem (g := g) he).1
    rw [← hs,star_iff hx] at hv
    rcases hv with h₁|h₂
    · exact ⟨((g e).1,true),h₁⟩
    · exact ⟨((g e).1,false),h₂⟩
  have hnc : PathSubtour.Nonconstant (f ∘ p) := by
    obtain ⟨C,D,hCD⟩ := hf
    obtain ⟨v,rfl⟩ := hsurj C
    obtain ⟨w,rfl⟩ := hsurj D
    exact ⟨v,w,hCD⟩
  have hlabel (C : ↥P) (e : E) (he : e ∈ C.val) (v : V)
      (hv : e ∈ star g v) : p (v,decide (e ∈ M v)) = C := by
    have hvC := (vertex_iff hl).mpr ⟨e,mem_inter.mpr ⟨he,hv⟩⟩
    rw [← hs,star_iff hx] at hvC
    by_cases hm : e ∈ M v
    · have hi : (h v).1.val = C.val := by
        by_contra hne
        exact disjoint_left.mp (hd (h v).1.property C.property hne) (mem_inter.mp hm).1 he
      simpa only [p,decide_eq_true hm, if_true] using (Subtype.ext hi : (h v).1 = C)
    · have hne : (h v).1 ≠ C := by
        intro hh
        exact hm (mem_inter.mpr ⟨by rwa [hh],hv⟩)
      simp [p,hm,hvC.resolve_left hne]
  have hsame (e : E) : p (halves g M (.inl e)).1 = p (halves g M (.inl e)).2 := by
    obtain ⟨C,hC,he⟩ := mem_biUnion.mp (hu.symm ▸ mem_univ e : e ∈ P.biUnion id)
    exact (hlabel ⟨C,hC⟩ e he _ ((star_iff hl).mpr (.inl rfl))).trans
      (hlabel ⟨C,hC⟩ e he _ ((star_iff hl).mpr (.inr rfl))).symm
  have hbound := halves_three hg hl h6 hn hM _ hnc
  rw [boundary,Fintype.sum_sum_type] at hbound
  have hzero (e : E) : jump ((f ∘ p) (halves g M (.inl e)).1)
      ((f ∘ p) (halves g M (.inl e)).2) = 0 := by simp [Function.comp_apply,hsame,jump]
  simp only [hzero,sum_const_zero,zero_add] at hbound
  apply hbound.trans_eq
  unfold boundary
  refine sum_congr rfl fun v _ => ?_
  change jump (f (h v).2) (f (h v).1) = jump (f (h v).1) (f (h v).2)
  cases f (h v).2 <;> cases f (h v).1 <;> rfl

#print axioms contacts_three

end
end RailBridge.Paired
