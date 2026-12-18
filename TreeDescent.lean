import DescentColors
import TreeShore

/-!
# Trees from a bound on the number of lower neighbors

Count each internal edge at its higher end.
A vertex with minimum height in the shore has no such edge.
-/

namespace RailBridge

open Finset

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (d : V → I × I)

theorem descent_tree_rank [Nonempty I] (hall : Connected d univ)
    (w : I → ℕ) (hw : ∀ e, w (d e).1 ≠ w (d e).2)
    (h : ∀ i, (descendingEdges d w i).card ≤ 11) :
    ∃ color : I → Fin 3, ∀ A : Finset V,
      ((univ.filter fun v => color (d v).1 = color (d v).2) \ A).card +
        3 * repairRank d ∅ A ≤ 3 * repairRank d ∅ univ := by
  obtain ⟨c,hc⟩ := descent_colors d w h
  refine ⟨c,tree_rank_lower d hall _ ?_⟩
  intro S hS
  let H := univ.filter fun v => c (d v).1 = c (d v).2
  let J (i) := (descendingEdges d w i).filter fun v => c (d v).1 = c (d v).2
  obtain ⟨z,hz,hmin⟩ := exists_min_image S w hS
  have hsub : (H.filter fun v => (d v).1 ∈ S ∧ (d v).2 ∈ S) ⊆ (S.erase z).biUnion J := by
    intro v hv
    obtain ⟨he,h₁,h₂⟩ := mem_filter.mp hv
    have hsame := (mem_filter.mp he).2
    rcases lt_or_gt_of_ne (hw v) with hv | hv
    · have hn : (d v).2 ≠ z := fun h => (ne_of_lt ((hmin _ h₁).trans_lt hv)) (congrArg w h.symm)
      exact mem_biUnion.mpr ⟨_,mem_erase.mpr ⟨hn,h₂⟩,mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,Or.inr ⟨rfl,hv⟩⟩,hsame⟩⟩
    have hn : (d v).1 ≠ z := fun h => (ne_of_lt ((hmin _ h₂).trans_lt hv)) (congrArg w h.symm)
    exact mem_biUnion.mpr ⟨_,mem_erase.mpr ⟨hn,h₁⟩,mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,Or.inl ⟨rfl,hv⟩⟩,hsame⟩⟩
  have hsum := ((card_le_card hsub).trans card_biUnion_le).trans (sum_le_sum fun i _ => hc i)
  rw [sum_const,smul_eq_mul,card_erase_of_mem hz] at hsum
  change (H.filter fun v => (d v).1 ∈ S ∧ (d v).2 ∈ S).card + 3 ≤ _
  have := card_pos.mpr hS
  omega

#print axioms descent_tree_rank

end RailBridge
