import RowOverlap
import MarkLinks

/-!
# Paid edges that change the number of connections in an exchange

Add the same edges K to two graphs X and Z. Start with a forest T
that gives all the new connections over Z. Extend T by a forest U
for the connections still necessary over X. Each edge of U crosses
a cut of X with T and the other edges of U. Its ends already have
a connection through Z and T.
-/

namespace RailBridge.Paired
open Finset Uniform
noncomputable section

variable {W E : Type} [Fintype W] [DecidableEq W] [Nonempty W] [Fintype E] [DecidableEq E]
    {G : E → W × W} {X Z K P : Finset E}

private theorem parts_add (hall : Connected G univ) (X T : Finset E) :
    (clusters G X univ).parts.card ≤ (clusters G (X ∪ T) univ).parts.card + T.card := by
  obtain ⟨L,hL,hc⟩ := parts_extension hall (X ∪ T)
  rw [union_assoc] at hL
  have ha := parts_completion hall hL
  have ht := card_union_le T L
  omega

/-- A minimal subset of K that preserves its connections over X has one
edge for each decrease in the component count. -/
theorem extension_forest (hall : Connected G univ) (X K : Finset E) :
    ∃ T ⊆ K, Spans G (X ∪ T) K ∧
      (∀ d ∈ T, ¬ Spans G (X ∪ T.erase d) {d}) ∧
      (clusters G (X ∪ K) univ).parts.card + T.card = (clusters G X univ).parts.card := by
  classical
  let A := K.powerset.filter fun T => Spans G (X ∪ T) K
  have hm : K ∈ A := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,
    fun _ hf e he => hf e (mem_union_right _ he)⟩
  obtain ⟨T,hT,hmin⟩ := exists_min_image A card ⟨K,hm⟩
  obtain ⟨ht,hs⟩ := mem_filter.mp hT
  have hb (d) (hd : d ∈ T) : ¬ Spans G (X ∪ T.erase d) {d} := by
    intro h
    refine (not_le.mpr (card_erase_lt_of_mem hd)) (hmin _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp ht)),?_⟩))
    intro f hf
    refine hs f fun e he => ?_
    by_cases he' : e = d
    · exact h f hf _ (mem_singleton.mpr he')
    exact hf e ((mem_union.mp he).elim (mem_union_left _)
      (fun h => mem_union_right _ (mem_erase.mpr ⟨he',h⟩)))
  refine ⟨T,mem_powerset.mp ht,hs,hb,?_⟩
  have h₁ := bridge_count hb
  have h₂ := parts_add hall X T
  have h₃ := refinement_cost (g := G) (X := K) (Y := X ∪ T) hs X
  rw [union_comm K X,union_right_comm,union_idempotent] at h₃
  have h₄ := clusters_mono (g := G) (U := univ) (union_subset_union (Subset.refl X)
    (mem_powerset.mp ht))
  omega

omit [Fintype E] [Fintype W] [DecidableEq W] [Nonempty W] in
private theorem cut_of_bridge {D U : Finset E} {d : E}
    (hb : ¬ Spans G (D ∪ U.erase d) {d}) :
    ∃ b : W → Bool, b (G d).1 ≠ b (G d).2 ∧
      ∀ i ∈ D ∪ U.erase d, b (G i).1 = b (G i).2 := by
  unfold Spans at hb
  push_neg at hb
  obtain ⟨b,hb,e,he,h⟩ := hb
  exact ⟨b,mem_singleton.mp he ▸ h,hb⟩

/-- Count paid edges of K that are independent over X with T, but
already have connections over Z with T. The count bounds the
difference between the two decreases of the deficit. -/
theorem exchange_forest (hall : Connected G univ) (X Z K P : Finset E) :
    ∃ T ⊆ K ∩ P, ∃ U ⊆ K ∩ P, Disjoint T U ∧
      Spans G ((Z ∪ Pᶜ) ∪ T) U ∧
      (∀ d ∈ U, ∃ b : W → Bool, b (G d).1 ≠ b (G d).2 ∧
        (∀ i ∈ ((X ∪ Pᶜ) ∪ T) ∪ U.erase d, b (G i).1 = b (G i).2) ∧
        ∃ i ∈ (Z \ X) ∩ P, b (G i).1 ≠ b (G i).2) ∧
      repairRank G X P + repairRank G (Z ∪ K) P ≤
        repairRank G Z P + repairRank G (X ∪ K) P + U.card := by
  obtain ⟨T,hT,hs,hb,ht⟩ := extension_forest hall (Z ∪ Pᶜ) K
  obtain ⟨U,hU,_,hc,hu⟩ := extension_forest hall ((X ∪ Pᶜ) ∪ T) K
  have hh (d) (hd : d ∈ U) : d ∈ P ∧ d ∉ T := by
    obtain ⟨b,hne,he⟩ := cut_of_bridge (hc d hd)
    exact ⟨by_contra fun hn => hne (he _ (mem_union_left _ (mem_union_left _
      (mem_union_right _ (mem_compl.mpr hn))))),
      fun ht' => hne (he _ (mem_union_left _ (mem_union_right _ ht')))⟩
  refine ⟨T,fun d hd => mem_inter.mpr ⟨hT hd,?_⟩,U,
    fun d hd => mem_inter.mpr ⟨hU hd,(hh d hd).1⟩,
    disjoint_left.mpr fun d ht' hd => (hh d hd).2 ht',
    fun b h i hi => hs b h i (hU hi),?_,?_⟩
  · obtain ⟨b,hne,he⟩ := cut_of_bridge (hb d hd)
    exact by_contra fun hn => hne (he _ (mem_union_left _ (mem_union_right _ (mem_compl.mpr hn))))
  · intro d hd
    obtain ⟨b,hne,he⟩ := cut_of_bridge (hc d hd)
    refine ⟨b,hne,he,?_⟩
    by_contra! hn
    refine hne (hs b ?_ d (hU hd))
    intro i hi
    by_cases hix : i ∈ X ∪ Pᶜ
    · exact he _ (mem_union_left _ (mem_union_left _ hix))
    rcases mem_union.mp hi with hi|hi
    · simp only [mem_union,mem_compl,not_or,not_not] at hix
      have hi' := (mem_union.mp hi).resolve_right (fun h => mem_compl.mp h hix.2)
      exact hn i (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hi',hix.1⟩,hix.2⟩)
    exact he _ (mem_union_left _ (mem_union_right _ hi))
  have ha := parts_add hall (X ∪ Pᶜ) T
  rw [union_assoc,union_eq_right.mpr hT,union_right_comm,parts_repair hall] at hu
  rw [union_right_comm,parts_repair hall,parts_repair hall] at ht
  rw [parts_repair hall] at ha
  omega

#print axioms exchange_forest

end
end RailBridge.Paired
