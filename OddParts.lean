import OddJoin
import GirthPrice.Growth

/-!
# Odd degrees away from two specified vertices

After deletion of two vertices, each proper cut still has at least two
edges. Deletion of two more edges leaves at most two components. Each
component has a connected even subset that omits at most one vertex.
-/

namespace RailBridge.Paired
open Finset Uniform CycleMidpoint
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {u t : V} {U : Finset V} {A : Finset E}

private theorem across_two (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (ht : t ≠ u)
    (hU : U = ({u,t} : Finset V)ᶜ) {B : Finset V} (hb : B.Nonempty) (hs : B ⊂ U) :
    2 ≤ (across g U B).card := by
  have ho : border g U ⊆ star g u ∪ star g t := by
    intro e he
    simp [hU] at he
    simp only [mem_union,star_iff hl]
    tauto
  have h₈ := (card_le_card ho).trans (card_union_le _ _)
  rw [hg.degree,hg.degree] at h₈
  have hlow {C : Finset V} (hc : C.Nonempty) (h : C ⊆ U)
      (hlow : (across g U C).card < 2) : 6 ≤ (border g C).card := by
    by_cases hsize : 2 ≤ C.card
    · rw [card_border_boundary]
      refine h6 C hsize ?_
      rw [← card_pair ht.symm]
      apply card_le_card
      intro x hx
      exact mem_compl.mpr (fun hy => mem_compl.mp (hU ▸ h hy : x ∈ ({u,t} : Finset V)ᶜ) hx)
    obtain ⟨v,hv⟩ := card_eq_one.mp (show C.card = 1 from by
      have := card_pos.mpr hc
      omega)
    subst C
    have hne := singleton_subset_iff.mp h
    simp [hU] at hne
    have hi := card_le_card (inter_subset_inter ho (Subset.refl (border g {v})))
    rw [union_inter_distrib_right] at hi
    have hi' := hi.trans (card_union_le _ _)
    have hdeg := border_decomp (g := g) h
    have heq : border g {v} = star g v := by ext e; simp [star]
    rw [heq,hg.degree] at hdeg
    rw [heq] at hi'
    have := h6.simple hg hn u v (Ne.symm hne.1)
    have := h6.simple hg hn t v (Ne.symm hne.2)
    omega
  apply le_of_not_gt
  intro ha
  have h₁ := hlow hb hs.subset ha
  have h₂ := hlow (sdiff_nonempty.mpr hs.2) sdiff_subset
    (show (across g U (U \ B)).card < 2 by rwa [across_flip])
  rw [border_decomp hs.subset] at h₁
  rw [border_decomp (show U \ B ⊆ U from sdiff_subset), across_flip, ports_compl hs.subset] at h₂
  have := card_le_card (inter_subset_left (s₁ := border g U) (s₂ := border g B))
  omega

private theorem parts_two (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (ht : t ≠ u)
    (hU : U = ({u,t} : Finset V)ᶜ) (ha : A.card ≤ 2) :
    (clusters g (univ \ A) U).parts.card ≤ 2 := by
  let P := clusters g (univ \ A) U
  have hsub : ((inside g U).filter fun e => P.part (g e).1 ≠ P.part (g e).2) ⊆ A := by
    intro e he
    obtain ⟨hi,hne⟩ := mem_filter.mp he
    obtain ⟨h₁,h₂⟩ := mem_inside.mp hi
    by_contra hx
    have hmem : P.part (g e).1 ∈ P.parts := P.part_mem.mpr h₁
    have hv : (g e).2 ∈ P.part (g e).1 := mem_part.mpr
      ⟨h₁,h₂,fun _ hf => hf _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hx⟩,hi⟩)⟩
    exact hne (P.part_eq_of_mem hmem hv).symm
  change P.parts.card ≤ 2
  by_cases hj : Joins g (univ \ A) U
  · have : P.parts.card = 1 := (joins_iff (by
      rw [hU]
      apply card_pos.mp
      rw [card_compl,card_pair ht.symm]
      omega)).mp hj
    omega
  have hle : ∑ _ ∈ P.parts, 2 ≤ ∑ B ∈ P.parts, (across g U B).card := by
    apply sum_le_sum
    intro B hB
    obtain ⟨hb,hs,hj',_⟩ := mem_clusters.mp hB
    exact across_two hg hl h6 hn ht hU hb
      (hs.eq_or_ssubset.resolve_left fun he => hj (he ▸ hj'))
  rw [sum_const,smul_eq_mul,across_sum] at hle
  have := card_le_card hsub
  omega

/-- At most two vertices outside the specified pair have degree zero.
Each other vertex outside that pair has odd degree. -/
theorem odd_outside_pair (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V) (ht : t ≠ u)
    (hU : U = ({u,t} : Finset V)ᶜ) (ha : A.card ≤ 2) :
    ∃ R ⊆ U, R.card ≤ 2 ∧ ∃ L ⊆ inside g (U \ R) \ A,
      ∀ v ∈ U \ R, Odd (L ∩ star g v).card := by
  let P := clusters g (univ \ A) U
  have heven (B : Finset V) (hB : B ∈ P.parts) :
      ∃ S ⊆ B, Even S.card ∧ (B \ S).card ≤ 1 ∧ Joins g (univ \ A) S := by
    have hj := (mem_clusters.mp hB).2.2.1
    by_cases h : Even B.card
    · exact ⟨B,Subset.rfl,h,by simp,hj⟩
    by_cases h₁ : B.card ≤ 1
    · exact ⟨∅,empty_subset _,by simp,by simpa using h₁,fun _ hv => (not_mem_empty _ hv).elim⟩
    obtain ⟨S,hS,T,hT,hs,_,hc⟩ := exists_seed_tree hj (n := B.card - 1) (by omega) (by omega)
    rw [Nat.even_iff] at h
    exact ⟨S,hS,by rw [Nat.even_iff]; omega,by rw [card_sdiff hS]; omega,
      joins_mono hc (hT.trans inter_subset_left)⟩
  choose! S hS hse hsmall hj using heven
  let R := P.parts.biUnion fun B => B \ S B
  have hr : R ⊆ U := by
    intro v hv
    obtain ⟨B,hB,hvB⟩ := mem_biUnion.mp hv
    exact P.le hB (mem_sdiff.mp hvB).1
  have hcard : R.card ≤ 2 := by
    refine card_biUnion_le.trans ((sum_le_sum hsmall).trans ?_)
    simpa using parts_two hg hl h6 hn ht hU ha
  have hu : U \ R = P.parts.biUnion S := by
    ext v
    constructor
    · intro h
      obtain ⟨hv,hr'⟩ := mem_sdiff.mp h
      have hp := P.part_mem.mpr hv
      refine mem_biUnion.mpr ⟨_,hp,?_⟩
      refine by_contra fun hn' => ?_
      exact hr' (mem_biUnion.mpr ⟨_,hp,mem_sdiff.mpr ⟨P.mem_part_self.mpr hv,hn'⟩⟩)
    · intro h
      obtain ⟨B,hB,hv⟩ := mem_biUnion.mp h
      have hvB := hS B hB hv
      refine mem_sdiff.mpr ⟨P.le hB hvB,?_⟩
      intro hvR
      obtain ⟨C,hC,hv'⟩ := mem_biUnion.mp hvR
      have hc : C = B := (P.part_eq_of_mem hC (mem_sdiff.mp hv').1).symm.trans
        (P.part_eq_of_mem hB hvB)
      exact (mem_sdiff.mp hv').2 (hc ▸ hv)
  have hd : (P.parts : Set (Finset V)).PairwiseDisjoint S :=
    fun B hB C hC hne => (P.disjoint hB hC hne).mono (hS B hB) (hS C hC)
  let z : V → ZMod 2 := fun v => if v ∈ U \ R then 1 else 0
  obtain ⟨L,hL,hm⟩ := exists_marked_subset (g := g) (C := inside g (U \ R) \ A) z (by
    intro f hf
    simp only [z,ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
    rw [hu,sum_biUnion hd]
    apply sum_eq_zero
    intro B hB
    rcases (S B).eq_empty_or_nonempty with h | ⟨x,hx⟩
    · simp [h]
    have hsub : S B ⊆ U \ R := by rw [hu]; exact subset_biUnion_of_mem S hB
    have hc (y : V) (hy : y ∈ S B) : f y = f x := by
      have hc' := hj B hB y hy x hx (fun v => decide (f v = f x)) (by
        intro e he
        obtain ⟨he',hi⟩ := mem_inter.mp he
        obtain ⟨h₁,h₂⟩ := mem_inside.mp hi
        have heq : f (g e).1 = f (g e).2 := sub_eq_zero.mp (hf e
          (mem_sdiff.mpr ⟨mem_inside.mpr ⟨hsub h₁,hsub h₂⟩,(mem_sdiff.mp he').2⟩))
        simp only [heq])
      simpa using hc'
    rw [sum_congr rfl hc,sum_const,nsmul_eq_mul]
    exact mul_eq_zero_of_left
      ((ZMod.natCast_zmod_eq_zero_iff_dvd _ 2).mpr (even_iff_two_dvd.mp (hse B hB))) _)
  refine ⟨R,hr,hcard,L,hL,fun v hv => ?_⟩
  rw [← Nat.not_even_iff_odd,← ZMod.eq_zero_iff_even,hm.parity hl]
  simp only [z,if_pos hv,one_ne_zero,not_false_eq_true]

#print axioms odd_outside_pair
end
end RailBridge.Paired
