import FactorSwaps.Adjoin
import FactorSwaps.Layers

/-!
# A sum of deficits for disjoint shores

The component estimate only needs a total deficit of at most ten
on each disjoint layer. It permits five disjoint shores of width eight.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B : Finset V} {u v : V}
    {k : E → Fin 4}


open scoped Classical

/-- A disjoint family of sets of size four or more has enough exits in total. -/
def PackedCuts (g : E → V × V) : Prop :=
  ∀ F : Finset (Finset V), (F : Set (Finset V)).PairwiseDisjoint id →
    (∀ A ∈ F, 4 ≤ A.card) → 10 * F.card ≤ 10 + ∑ A ∈ F, (border g A).card

private theorem other_shore {F : Finset (Finset V)}
    (hd : (F : Set (Finset V)).PairwiseDisjoint id) (hs : ∀ A ∈ F, 4 ≤ A.card)
    (ht : 1 < F.card) (ha : A ∈ F) : 4 ≤ Aᶜ.card := by
  obtain ⟨B,hb,hba⟩ := exists_mem_not_mem_of_card_lt_card
    (show ({A} : Finset (Finset V)).card < F.card by simpa using ht)
  have h : Disjoint B A := hd hb ha (by simpa using hba)
  exact (hs B hb).trans (card_le_card fun v hv =>
    mem_compl.mpr fun hv' => disjoint_left.mp h hv hv')

omit [DecidableEq E] in
theorem ten_packed (hw : Ten.CutBound g) : PackedCuts g := by
  intro F hd hs
  by_cases ht : 1 < F.card
  · have h := sum_le_sum (s := F) fun A ha => Ten.ten_lower hw (hs A ha) (other_shore hd hs ht ha)
    rw [sum_const,smul_eq_mul] at h
    omega
  omega

theorem eight_packed (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h8 : ∀ A : Finset V, 4 ≤ A.card → 4 ≤ Aᶜ.card → 8 ≤ (border g A).card)
    (h5 : ∀ F : Finset (Finset V), (F : Set (Finset V)).PairwiseDisjoint id →
      (∀ A ∈ F, 4 ≤ A.card ∧ 4 ≤ Aᶜ.card ∧ (border g A).card = 8) → F.card ≤ 5) :
    PackedCuts g := by
  intro F hd hs
  by_cases ht : 1 < F.card
  · have h (A : Finset V) (ha : A ∈ F) :
        10 ≤ (border g A).card + 2 * (if (border g A).card = 8 then 1 else 0) := by
      have := h8 A (hs A ha) (other_shore hd hs ht ha)
      have := paid_counts hg hl A
      split <;> omega
    have hsum := sum_le_sum h
    rw [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum,← card_filter] at hsum
    have hp := h5 (F.filter fun A => (border g A).card = 8)
      (fun _ ha _ hb h => hd (mem_filter.mp ha).1 (mem_filter.mp hb).1 h)
      fun A ha => ⟨hs A (mem_filter.mp ha).1,other_shore hd hs ht (mem_filter.mp ha).1,
        (mem_filter.mp ha).2⟩
    omega
  omega

private theorem disjoint_additions {L : Finset V}
    (hg : Quartic g) (ha : A ⊆ L) (hb : B ⊆ L) (hd : Disjoint A B) :
    Disjoint (A ∪ additions g L A) (B ∪ additions g L B) := by
  refine disjoint_left.mpr fun v hv hv' => ?_
  rcases mem_union.mp hv with h|h <;> rcases mem_union.mp hv' with k|k
  · exact disjoint_left.mp hd h k
  · exact mem_compl.mp (mem_filter.mp k).1 (ha h)
  · exact mem_compl.mp (mem_filter.mp h).1 (hb k)
  have hout := mem_compl.mp (mem_filter.mp h).1
  have hsub : portsTo g A v ∪ portsTo g B v ⊆ portsTo g L v := by
    rw [← ports_filter ha hout,← ports_filter hb hout]
    exact union_subset (filter_subset _ _) (filter_subset _ _)
  have hd' : Disjoint (portsTo g A v) (portsTo g B v) := by
    rw [← ports_filter ha hout,← ports_filter hb hout]
    exact disjoint_left.mpr fun _ hx hy =>
      disjoint_left.mp hd (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have hle := (card_le_card hsub).trans (ports_le hg L v)
  rw [card_union_of_disjoint hd'] at hle
  have := (mem_filter.mp h).2
  have := (mem_filter.mp k).2
  omega

#print axioms eight_packed


variable {I : Type} [Fintype I] {H : I → Finset V}

/-- After the additions the sets in each layer remain disjoint. -/
theorem family_lower (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (hw : PackedCuts g)
    (hs : ∀ i, H i ⊆ large g D) (hc : ∀ i, Closed g D (H i)) (hn : ∀ i, (H i).Nonempty)
    (ht : Nested H) (hm : ∀ v ∈ large g D, multiplicity H v ≤ 6) :
    10 * Fintype.card I + 2 * (∑ i, (additions g (large g D) (H i)).card) ≤
      60 + ∑ i, (border g (H i)).card := by
  let L := large g D
  let W (i : I) := H i ∪ additions g L (H i)
  have hall (v) : multiplicity H v ≤ 6 := by
    by_cases h : v ∈ large g D
    · exact hm v h
    have h' (i : I) : v ∉ H i := fun hi => h (hs i hi)
    simp [multiplicity,h']
  obtain ⟨f,hf⟩ := ht.layers hn hall
  have hcost (t : Fin 6) :
      ∑ _i ∈ univ.filter (fun i => f i = t), 10 ≤
        10 + ∑ i ∈ univ.filter (fun i => f i = t), (border g (W i)).card := by
    let C := univ.filter (fun i => f i = t)
    have hd (i) (hi : i ∈ C) (j) (hj : j ∈ C) (hne : i ≠ j) : Disjoint (W i) (W j) :=
      disjoint_additions hg (hs i) (hs j) (hf i j
        ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) hne)
    have hinj : Set.InjOn W ↑C := by
      intro i hi j hj hij
      by_contra hne
      obtain ⟨v,hv⟩ := hn i
      have hw' : v ∈ W i := mem_union_left _ hv
      exact disjoint_left.mp (hd i hi j hj hne) hw' (hij ▸ hw')
    have hp := hw (C.image W) (by
      intro A ha B hb hne
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
      exact hd i hi j hj (fun h => hne (congrArg W h))) (by
      intro A ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact (large_size (hc i) (hs i) (hn i)).trans (card_le_card subset_union_left))
    rw [card_image_of_injOn hinj,sum_image (fun _ hi _ hj h => hinj hi hj h)] at hp
    rw [sum_const,smul_eq_mul,mul_comm]
    exact hp
  have hsum := sum_le_sum (s := univ) fun t _ => hcost t
  rw [sum_add_distrib,sum_fiberwise,sum_fiberwise,sum_const,smul_eq_mul,
    card_univ,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at hsum
  have hsave := sum_le_sum (s := univ) fun i _ => savings hg hl (hs i)
  rw [sum_add_distrib,← mul_sum] at hsave
  unfold W L at hsum
  omega

#print axioms family_lower

end
end RailBridge.FactorSwap
