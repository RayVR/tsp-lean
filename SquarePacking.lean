import RepairLaw
import PartitionCharge

/-!
# Three connected edge sets with two copies of each edge

The integral repair theorem uses the partition bound.
The sum of the block cuts proves that a minimum cut of three suffices.
-/

namespace RailBridge

open Finset

variable {V I : Type} [Fintype V] [DecidableEq V] (d : V → I × I)

theorem square_packing_rank (hall : Connected d univ)
    (hr : ∀ P : Finset V, 3 * repairRank d ∅ P ≤ 2 * P.card) :
    ∃ W : Fin 3 → Finset V, (∀ j, Connected d (W j)) ∧ ∀ v, ∃ j, v ∉ W j := by
  obtain ⟨W,hW,hu⟩ := repair_pack (g := fun _ : Fin 3 => d) (b := fun _ => 2)
    (S := fun _ => ∅) (fun _ => hall) (fun P => by simpa [Nat.mul_comm] using hr P)
  refine ⟨W,fun t => by simpa using hW t,?_⟩
  intro v
  by_contra! h
  simpa [h] using hu v

omit [DecidableEq V] in
theorem connected_of_three_cut (h3 : ∀ f : I → Bool, (∃ i j, f i ≠ f j) →
      3 ≤ (univ.filter fun v => f (d v).1 ≠ f (d v).2).card) :
    Connected d univ := by
  intro f hf i j
  by_contra hij
  have h := h3 f ⟨i,j,hij⟩
  simp [fun v => hf v (mem_univ v)] at h

theorem three_cut_rank [Nonempty I] [Fintype I] [DecidableEq I] (h3 : ∀ f : I → Bool, (∃ i j, f i ≠ f j) →
      3 ≤ (univ.filter fun v => f (d v).1 ≠ f (d v).2).card) :
    ∀ P, 3 * repairRank d ∅ P ≤ 2 * P.card := by
  have hall := connected_of_three_cut d h3
  intro P
  obtain ⟨g,hg,he⟩ := repair_rank_labels hall ∅ P
  by_cases h : (univ.image g).card ≤ 1
  · omega
  have hsub : (univ.filter fun v => g (d v).1 ≠ g (d v).2) ⊆ P := by
    intro v hv
    exact Classical.byContradiction fun hn => (mem_filter.mp hv).2 (hg v (Or.inr hn))
  have hh := card_le_card hsub
  have hcut := partition_edges d g 3 (fun _ => 0) (by
    intro j hj ho
    obtain ⟨u,_,hu⟩ := mem_image.mp hj
    obtain ⟨w,hw⟩ := ho
    simpa using h3 (fun i => decide (g i = j)) ⟨u,w,by simp [hu,hw]⟩) (by omega)
  simp only [sum_const_zero,add_zero] at hcut
  omega

theorem square_packing [Nonempty I] [Fintype I] [DecidableEq I] (h3 : ∀ f : I → Bool, (∃ i j, f i ≠ f j) →
      3 ≤ (univ.filter fun v => f (d v).1 ≠ f (d v).2).card) :
    ∃ W : Fin 3 → Finset V, (∀ j, Connected d (W j)) ∧ ∀ v, ∃ j, v ∉ W j := by
  exact square_packing_rank d (connected_of_three_cut d h3) (three_cut_rank d h3)

#print axioms square_packing_rank
#print axioms square_packing

end RailBridge
