import CircuitFactors.Forests
import CircuitFactors.Preserve
import CircuitFactors.TriangleShore

/-!
# One factor pair on disjoint six-edge shores
-/

namespace RailBridge.Paired
open Finset CycleMidpoint Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {P : Finset (Finset V)}

omit [Fintype V] in
private theorem small_side (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    {Z : Finset E} (hz : ∀ v, (Z ∩ star g v).card = 2)
    {A : Finset V} (ha : A.card ≤ 2) (hd : (border g A).card = 6) :
    (Z ∩ border g A).Nonempty := by
  have hc := paid_counts hg hl A
  have hsum := shore_degrees hl Z A
  have hle : (Z ∩ inside g A).card ≤ (inside g A).card := card_le_card inter_subset_right
  simp only [hz,sum_const,smul_eq_mul] at hsum
  exact card_pos.mp (by omega)

/-- Disjoint six-edge shores can include triangles and two-vertex sets. -/
theorem split_disjoint_six (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hd : (P : Set (Finset V)).PairwiseDisjoint id)
    (ha : ∀ A ∈ P, (border g A).card = 6) :
    ∃ Z : Finset E, (∀ v, (Z ∩ star g v).card = 2) ∧
      (∀ v, ((univ \ Z) ∩ star g v).card = 2) ∧
      ∀ A ∈ P, (Z ∩ border g A).Nonempty ∧ ((univ \ Z) ∩ border g A).Nonempty := by
  let L := P.filter fun A => 4 ≤ A.card
  let T := P.filter fun A => A.card = 3
  let Q := T.image (inside g)
  have hL : (L : Set (Finset V)).PairwiseDisjoint id := by
    intro A hA B hB
    exact hd (mem_filter.mp hA).1 (mem_filter.mp hB).1
  have hs (A : Finset V) (hA : A ∈ L) :
      4 ≤ A.card ∧ (border g A).card = 6 ∧ ∀ v ∈ A, ∃ F : Finset E,
      Joins g F (A.erase v) ∧ Joins g (inside g A \ F) A := by
    obtain ⟨h,hc⟩ := mem_filter.mp hA
    have hcomp := paid_counts hg hl Aᶜ
    rw [border_compl,ha A h] at hcomp
    refine ⟨hc,ha _ h,?_⟩
    intro v hv
    obtain ⟨F,_,hj,hj',_⟩ := six_trees hg hl h6 hc (by omega) (ha A h) v hv
    exact ⟨F,hj,hj'⟩
  have hc (K) (hk : K ∈ Q) : Circuit g K := by
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hk
    obtain ⟨hA,h⟩ := mem_filter.mp hA
    have hcomp := paid_counts hg hl Aᶜ
    rw [border_compl,ha A hA] at hcomp
    exact (triangle_inside_circuit hg hl h6 h (by omega) (ha A hA)).1
  have hq : (Q : Set (Finset E)).PairwiseDisjoint id := by
    intro K hK J hJ hne
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hK
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hJ
    have h := hd (mem_filter.mp hA).1 (mem_filter.mp hB).1
      (fun h => hne (congrArg _ h))
    exact disjoint_left.mpr fun e he he' =>
      disjoint_left.mp h (mem_inside.mp he).1 (mem_inside.mp he').1
  have hf (K) (hk : K ∈ Q) (B) (hb : B ∈ L) : Disjoint (vertices g K) B := by
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hk
    obtain ⟨hA,h⟩ := mem_filter.mp hA
    obtain ⟨hB,h'⟩ := mem_filter.mp hb
    have hne : A ≠ B := by rintro rfl; omega
    exact (hd hA hB hne).mono_left (within (Subset.refl _))
  obtain ⟨Z,hz,hb,hsplit⟩ := cuts_and_circuits hg hl h6 hn hL hs hc hq hf
  refine ⟨Z,hz,rest_factor hg hz,?_⟩
  intro A hA
  rcases lt_trichotomy A.card 3 with h|h|h
  · exact ⟨small_side hg hl hz (by omega) (ha A hA),
      small_side hg hl (rest_factor hg hz) (by omega) (ha A hA)⟩
  · have hk : inside g A ∈ Q := mem_image_of_mem _ (mem_filter.mpr ⟨hA,h⟩)
    obtain ⟨v,hv,hred⟩ := hsplit _ hk
    exact triangle_split_border hg hl (hc _ hk) hz hv hred
  exact hb A (mem_filter.mpr ⟨hA,h⟩)

#print axioms split_disjoint_six

open TSPRealTours FractionalCuts

/-- It suffices to test partitions whose edges between parts contain no chosen cut.
The same twelve tours work for all metrics. -/
theorem disjoint_six_tours [Nontrivial V] (o : V) (hg : Quartic g)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g) (hn : 4 ≤ Fintype.card V)
    (hd : (P : Set (Finset V)).PairwiseDisjoint id)
    (ha : ∀ A ∈ P, (border g A).card = 6)
    (hpack : ∀ C : Finpartition (univ : Finset V),
      (∀ A ∈ C.parts, Joins g univ A ∧
        ∃ K ⊆ inside g A, ∀ v ∈ A, (K ∩ star g v).card = 2) →
      (∀ R ∈ P, ¬ border g R ⊆ C.parts.biUnion (border g)) →
      12 * C.parts.card ≤ 12 + ∑ A ∈ C.parts, (border g A).card) :
    ∃ l : Fin 6 × Bool → List V, (∀ i, IsTour o (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, pathCost c o (l i) o) / 12 ≤ 4 / 3 * objective c (graphPoint 4 g) := by
  obtain ⟨X,hv,hw,hcut⟩ := split_disjoint_six hg hl h6 hn hd ha
  apply factor_partition_tours o hg hl hv hw
  intro Y hy C hc
  apply hpack C
  · intro A hA
    obtain ⟨hj,_,K,hh,hdeg,_⟩ := hc A hA
    exact ⟨hj,K,hh,hdeg⟩
  intro R hr hsub
  have hhit : (Y ∩ border g R).Nonempty := by
    rcases hy with rfl|rfl
    · exact (hcut R hr).1
    exact (hcut R hr).2
  obtain ⟨e,he⟩ := hhit
  obtain ⟨A,hA,hb⟩ := mem_biUnion.mp (hsub (mem_inter.mp he).2)
  exact disjoint_left.mp (hc A hA).2.1 (mem_inter.mp he).1 hb

#print axioms disjoint_six_tours

end
end RailBridge.Paired
