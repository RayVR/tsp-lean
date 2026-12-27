import FactorContacts.LabelRank

/-!
# A boundary sum for disjoint large sets

The sets need not cover the graph. Each vertex outside them
supplies one unit, and each boundary edge supplies r units per incidence.
Apply the same count to free parts and to groups of common labels.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {L A : Finset V} {u v : V}
    {k : E → Fin 4} {t : ℕ}
    {f : V → Finset V} {R : Finset V} {w r : ℕ}

/-- For each large set after the first, charge w units to the whole family.
Each exit pays r units and each outside vertex pays one. -/
def ShoreSum (g : E → V × V) (w r : ℕ) : Prop :=
  ∀ F : Finset (Finset V), (F : Set (Finset V)).PairwiseDisjoint id →
    (∀ A ∈ F, 4 ≤ A.card) → w * F.card ≤ w +
      r * (∑ A ∈ F, (border g A).card) + (F.biUnion id)ᶜ.card

/-- Apply the count to the free parts with four or more vertices. -/
theorem ShoreSum.free (hw : ShoreSum g w r) (D : Finset E) :
    w * largeCount g D ≤ w +
      r * (∑ A ∈ (clusters g D univ).parts.filter fun B => 4 ≤ B.card, (border g A).card) +
        (large g D)ᶜ.card := by
  let P := clusters g D univ
  let F := P.parts.filter fun B => 4 ≤ B.card
  have hd : (F : Set (Finset V)).PairwiseDisjoint id :=
    fun _ ha _ hb hn => P.disjoint (mem_filter.mp ha).1 (mem_filter.mp hb).1 hn
  have he : F.biUnion id = large g D := by
    ext v
    constructor
    · intro hv
      obtain ⟨A,ha,hv⟩ := mem_biUnion.mp hv
      exact (part_large (mem_filter.mp ha).1 hv).mpr (mem_filter.mp ha).2
    exact fun hv => mem_biUnion.mpr ⟨cell g D v,
      mem_filter.mpr ⟨cell_mem _ _ _,in_large.mp hv⟩,mem_cell _ _ _⟩
  have h := hw F hd (fun _ ha => (mem_filter.mp ha).2)
  rw [he] at h
  exact h

/-- At each threshold the regions cover the large parts and have no edges
between them. Thus the boundary of their union pays all the incidences. -/
theorem ShoreSum.regions (hw : ShoreSum g w r)
    (hs : Separated (large g D) (labels g D k) t f)
    (hp : Proper g k) (hl : ∀ e, (g e).1 ≠ (g e).2) (ht : 2 ≤ t) (ht' : t ≤ 6) :
    let L := large g D
    w * (L.image f).card ≤ w + r * (border g (reach g L t)).card + Lᶜ.card := by
  intro L
  let S := L.image f
  let K := region g L t f
  let F := S.image K
  have he (A B : Finset V) (v : V) (h : v ∈ K A) (h' : v ∈ K B) : A = B :=
    (in_region.mp h).2.symm.trans (in_region.mp h').2
  have hd : (F : Set (Finset V)).PairwiseDisjoint id := by
    intro A ha B hb hn
    obtain ⟨a,_,rfl⟩ := mem_image.mp ha
    obtain ⟨b,_,rfl⟩ := mem_image.mp hb
    exact disjoint_left.mpr fun v hv hv' => hn (congrArg K (he a b v hv hv'))
  have hsize (a) (ha : a ∈ S) : 4 ≤ (K a).card := hs.region_size ht' ha
  have hinj : Set.InjOn K ↑S := by
    intro a ha b _ h
    obtain ⟨v,hv⟩ := card_pos.mp ((by decide : 0 < 4).trans_le (hsize a ha))
    exact he a b v hv (h ▸ hv)
  have hsub : L ⊆ F.biUnion id :=
    fun v hv => mem_biUnion.mpr ⟨K (f v),mem_image_of_mem K (mem_image_of_mem f hv),
      (in_inner hv).mpr rfl⟩
  have hc := hw F hd (by
    intro A ha
    obtain ⟨a,hs',rfl⟩ := mem_image.mp ha
    exact hsize a hs')
  unfold F at hc
  rw [card_image_iff.mpr hinj,sum_image hinj] at hc
  exact hc.trans (add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (region_total hs hp hl ht ht')) _)
    (card_le_card (compl_subset_compl.mpr hsub)))

theorem ShoreSum.outside (hw : ShoreSum g w r)
    (hs : Separated (large g D) (labels g D k) t f)
    (hg : Quartic g) (hp : Proper g k) (hl : ∀ e, (g e).1 ≠ (g e).2) (ht : 2 ≤ t) (ht' : t ≤ 6) :
    let L := large g D
    w * (L.image f).card ≤ w +
      r * (∑ v ∈ Lᶜ, sideCost t (portsTo g L v).card) + Lᶜ.card :=
  (hw.regions hs hp hl ht ht').trans
    (add_le_add (add_le_add le_rfl (Nat.mul_le_mul_left r (reach_bound hg hl _ _))) le_rfl)

#print axioms ShoreSum.regions

end
end RailBridge.FactorSwap
