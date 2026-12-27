import FactorSwaps.SixTours
import FreeSpan

/-!
# Components on the union of the large parts

Restrict the two colors to the same set of vertices.
The component counts of the union and intersection control their sum.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B L R : Finset V} {u v : V}

private theorem restricted_cell (hv : v ∈ L) (g : E → V × V) (X : Finset E) :
    cell g (X ∩ inside g L) v = (clusters g X L).part v := by
  ext w
  have hi : inside g (univ : Finset V) = univ := by ext; simp [mem_inside]
  have hp : (paths g (X ∩ inside g L) univ).r v w ↔ (paths g X L).r v w := by
    simp only [paths,hi,inter_univ]
  have hh : (paths g X L).r v w → w ∈ L := by
    intro h
    have := h (fun u => decide (u ∈ L)) (fun e he => by
      obtain ⟨h₁,h₂⟩ := mem_inside.mp (mem_inter.mp he).2
      simp [h₁,h₂])
    simpa [hv] using this
  simp only [cell,mem_part,mem_univ,hv,true_and,hp]
  exact ⟨fun h => ⟨hh h,h⟩,And.right⟩

private theorem outside_cell (hv : v ∉ L) (g : E → V × V) (X : Finset E) :
    cell g (X ∩ inside g L) v = {v} := by
  refine Subset.antisymm (fun w hw => ?_) (singleton_subset_iff.mpr (mem_cell _ _ _))
  have h := (mem_part.mp hw).2.2 (fun u => decide (v = u)) (fun e he => by
    obtain ⟨h₁,h₂⟩ := mem_inside.mp (mem_inter.mp (mem_inter.mp he).1).2
    simp [show v ≠ (g e).1 from fun h => hv (h ▸ h₁),
      show v ≠ (g e).2 from fun h => hv (h ▸ h₂)])
  simpa [eq_comm] using h

theorem restricted_count (g : E → V × V) (X : Finset E) (L : Finset V) :
    (clusters g (X ∩ inside g L) univ).parts.card =
      (clusters g X L).parts.card + Lᶜ.card := by
  let P := clusters g X L
  have he : (clusters g (X ∩ inside g L) univ).parts =
      P.parts ∪ Lᶜ.image (fun v => {v}) := by
    ext A
    constructor
    · intro ha
      obtain ⟨v,hv⟩ := (clusters g (X ∩ inside g L) univ).nonempty_of_mem_parts ha
      have hh : cell g (X ∩ inside g L) v = A :=
        (clusters g (X ∩ inside g L) univ).part_eq_of_mem ha hv
      rw [← hh]
      by_cases ht : v ∈ L
      · rw [restricted_cell ht]
        exact mem_union_left _ (P.part_mem.mpr ht)
      rw [outside_cell ht]
      exact mem_union_right _ (mem_image_of_mem _ (mem_compl.mpr ht))
    intro ha
    rcases mem_union.mp ha with h|h
    · obtain ⟨v,hv⟩ := P.nonempty_of_mem_parts h
      have ht := P.le h hv
      rw [← P.part_eq_of_mem h hv,show P = clusters g X L from rfl,← restricted_cell ht]
      exact cell_mem _ _ _
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    rw [← outside_cell (mem_compl.mp hv) g X]
    exact cell_mem _ _ _
  have hd : Disjoint P.parts (Lᶜ.image (fun v => {v})) := by
    refine disjoint_left.mpr (fun A ha hb => ?_)
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    exact mem_compl.mp hv (P.le ha (mem_singleton_self v))
  rw [he,card_union_of_disjoint hd,card_image_of_injective _ (fun _ _ h => singleton_injective h)]

theorem restricted_pair [Nonempty V] (hc : Connected g univ) (D X : Finset E) (L : Finset V) :
    (clusters g (X ∪ D) L).parts.card + (clusters g ((univ \ X) ∪ D) L).parts.card ≤
      (clusters g D L).parts.card + (clusters g univ L).parts.card := by
  let T := inside g L
  have ha : X ∩ T ∪ (univ \ X) ∩ T = T := by ext; simp; tauto
  have hb : X ∩ T ∩ ((univ \ X) ∩ T) = ∅ := by ext; simp; tauto
  have h := parts_union hc (D ∩ T) (X ∩ T) ((univ \ X) ∩ T)
  rw [ha,hb,union_empty,union_eq_right.mpr (inter_subset_right : D ∩ T ⊆ T),
    ← union_inter_distrib_right,← union_inter_distrib_right,union_comm D,union_comm D] at h
  have ht := restricted_count g univ L
  rw [univ_inter] at ht
  unfold T at h
  rw [restricted_count,restricted_count,ht,restricted_count] at h
  omega

#print axioms restricted_pair

end
end RailBridge.FactorSwap
