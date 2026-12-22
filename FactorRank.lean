import IncidenceCuts
import ProperRank

/-!
# The joint rank of two factors

Contract the components of the free edges in each factor. Each component with two
or more vertices gives one pair of factor labels. Identify these pairs.
Only isolated vertices can have different labels.
-/

namespace RailBridge.Binary
open Finset Paired Uniform

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Each isolated vertex reduces the bound on the sum of four ranks by one. -/
theorem two_factor_rank [Nonempty V] (g : E → V × V) (x : E → ZMod 2) (hg : Quartic g)
    (hxcut : ∀ u w, OnParts g x 0 u → OnParts g x 1 w →
      (∀ v, u v = w v) ∨ 4 ≤ (univ.filter fun v => u v ≠ w v).card)
    (P : Finset E) :
    2 * (repairRank g (univ.filter fun e => x e = 0) P +
      repairRank g (univ.filter fun e => x e = 1) P) +
      ((Uniform.clusters g Pᶜ univ).parts.filter fun A => A.card = 1).card ≤
    2 * repairRank g ∅ P := by
  classical
  let S (a : ZMod 2) := univ.filter fun e => x e = a
  let C := clusters g Pᶜ univ
  let L := C.parts.filter fun A => A.card = 1
  let T (a : ZMod 2) := clusters g (S a ∪ Pᶜ) univ
  let l (a) (v : V) : ↥(T a).parts :=
    ⟨(T a).part v, (T a).part_mem.mpr (mem_univ v)⟩
  have hsurj (a) : Function.Surjective (l a) := (free_fibres g (S a ∪ Pᶜ)).1
  let K := ↥(T 0).parts ⊕ ↥(T 1).parts
  let k (v : V) : K × K := (Sum.inl (l 0 v), Sum.inr (l 1 v))
  have hcover (p : K) : ∃ v, p = (k v).1 ∨ p = (k v).2 := by
    rcases p with p | p
    · obtain ⟨v,rfl⟩ := hsurj 0 p
      exact ⟨v,.inl rfl⟩
    · obtain ⟨v,rfl⟩ := hsurj 1 p
      exact ⟨v,.inr rfl⟩
  have hedge (a) (e) (he : x e = a) : l a (g e).1 = l a (g e).2 :=
    (free_fibres g (S a ∪ Pᶜ)).2.2 e (mem_union_left _ (by simp [S,he]))
  have hfour := incidence_four (x := x) hg k hcover (fun b e =>
    ⟨fun he => congrArg (fun j => b (.inl j)) (hedge 0 e he),
     fun he => congrArg (fun j => b (.inr j)) (hedge 1 e he)⟩) hxcut
  let rep (A : Finset V) := if h : A.Nonempty then h.choose else Classical.arbitrary V
  obtain ⟨H,hmerge,hH⟩ := finite_label_merge (C.parts \ L)
    (fun A => (k (rep A)).1) (fun A => (k (rep A)).2)
  let U := univ.filter fun v => (C.part v).card = 1
  have hu : U.card ≤ L.card := by
    have hi : U.image (fun v => ({v} : Finset V)) ⊆ L := by
      intro A hA
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hA
      obtain ⟨w,hw⟩ := card_eq_one.mp (mem_filter.mp hv).2
      have hpart := C.part_mem.mpr (mem_univ v)
      have hself := C.mem_part_self.mpr (mem_univ v)
      rw [hw] at hpart hself
      exact mem_filter.mpr ⟨by rwa [mem_singleton.mp hself],card_singleton _⟩
    simpa [card_image_of_injective _ singleton_injective] using card_le_card hi
  have hfree (v : V) (hv : v ∉ U) : H (k v).1 = H (k v).2 := by
    have ha : C.part v ∈ C.parts \ L := by
      refine mem_sdiff.mpr ⟨C.part_mem.mpr (mem_univ _), fun h => hv ?_⟩
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    have hn : (C.part v).Nonempty := ⟨v,C.mem_part_self.mpr (mem_univ v)⟩
    have hr : rep (C.part v) ∈ C.part v := by
      unfold rep
      rw [dif_pos hn]
      exact hn.choose_spec
    have hpath := (mem_part.mp hr).2.2
    have heq (a) : l a v = l a (rep (C.part v)) := by
      apply ((free_fibres g (S a ∪ Pᶜ)).2.1 _ _).mpr
      exact fun f hf => hpath f fun e he => hf e (mem_inter.mpr
        ⟨mem_union_right _ (mem_inter.mp he).1, (mem_inter.mp he).2⟩)
    simpa only [k, ← heq] using hmerge _ ha
  have hsmall : 2 * (univ.image H).card ≤ L.card + 2 := by
    by_cases h : 1 < (univ.image H).card
    · have := count_crossing_edges hfour U H hfree h
      omega
    · omega
  have hall := connected_of_four_cuts hg.cuts
  have ht (a) : (T a).parts.card = repairRank g (S a) P + 1 :=
    parts_repair hall (S a) P
  have hc : C.parts.card = repairRank g ∅ P + 1 := by
    simpa [C] using parts_repair hall ∅ P
  have hsplit := card_sdiff_add_card_inter C.parts L
  rw [inter_eq_right.mpr (show L ⊆ C.parts from filter_subset _ _)] at hsplit
  simp only [K, Fintype.card_sum, Fintype.card_coe, ht] at hH
  have hl : L.card ≤ C.parts.card := card_le_card (filter_subset _ _)
  change 2 * (repairRank g (S 0) P + repairRank g (S 1) P) + L.card ≤ 2 * repairRank g ∅ P
  omega

#print axioms two_factor_rank
end
end RailBridge.Binary
