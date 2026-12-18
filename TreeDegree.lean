import DescentDegree
import TreeShore

/-!
# Three trees and maximum degree seventeen

At most five monochromatic edges meet each vertex.
In a simple graph, an internal degree is also less than the size of its shore.
The two estimates give the internal edge bound on each nonempty shore.
-/

namespace RailBridge

open Finset

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (d : V → I × I)
    (hl : ∀ v, (d v).1 ≠ (d v).2)
    (hs : Function.Injective (fun v => ({(d v).1, (d v).2} : Finset I)))

omit [Fintype I] [DecidableEq V] [Fintype V] in
include hl hs in
theorem degree_in_shore (S : Finset I) (E : Finset V)
    (he : ∀ e ∈ E, (d e).1 ∈ S ∧ (d e).2 ∈ S) (i : I) (hi : i ∈ S) :
    (E.filter fun e => (d e).1 = i ∨ (d e).2 = i).card ≤ S.card - 1 := by
  have hx (v) (hv : (d v).1 = i ∨ (d v).2 = i) :
      ({(d v).1, (d v).2} : Finset I) = {i, otherEnd d i v} := by
    rcases hv with rfl | rfl
    · simp [otherEnd]
    simp [otherEnd,hl v,pair_comm]
  rw [← card_erase_of_mem hi]
  refine card_le_card_of_injOn (otherEnd d i) ?_ ?_
  · intro v hv
    obtain ⟨hv',hv''⟩ := mem_filter.mp hv
    have hvS := he v hv'
    rcases hv'' with rfl | rfl
    · simp [otherEnd,hvS,(hl v).symm]
    simp [otherEnd,hvS,hl v]
  intro v hv w hw h
  apply hs
  simp only [hx v (mem_filter.mp hv).2,hx w (mem_filter.mp hw).2,h]

omit [Fintype I] [DecidableEq V] [Fintype V] in
include hl in
theorem internal_twice (S : Finset I) (E : Finset V)
    (he : ∀ e ∈ E, (d e).1 ∈ S ∧ (d e).2 ∈ S) :
    (∑ i ∈ S, (E.filter fun v => (d v).1 = i ∨ (d v).2 = i).card) = E.card * 2 := by
  let r := fun i v => (d v).1 = i ∨ (d v).2 = i
  have htwo (e) (h : e ∈ E) : (S.bipartiteBelow r e).card = 2 := by
    have hpair : S.bipartiteBelow r e = {(d e).1, (d e).2} := by
      ext i
      simp only [bipartiteBelow,r,mem_filter,mem_insert,mem_singleton]
      exact ⟨fun h => h.2.imp Eq.symm Eq.symm, by rintro (rfl|rfl) <;> simp [he e h]⟩
    rw [hpair,card_pair (hl e)]
  change (∑ i ∈ S, (E.bipartiteAbove r i).card) = _
  rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow,
    sum_congr rfl htwo,sum_const,smul_eq_mul]

omit [Fintype I] [DecidableEq V] [Fintype V] in
include hl hs in
theorem five_degree_shore (H : Finset V)
    (h5 : ∀ i, (H.filter fun e => (d e).1 = i ∨ (d e).2 = i).card ≤ 5)
    (S : Finset I) (hS : S.Nonempty) :
    (H.filter fun v => (d v).1 ∈ S ∧ (d v).2 ∈ S).card + 3 ≤ 3 * S.card := by
  let E := H.filter fun e => (d e).1 ∈ S ∧ (d e).2 ∈ S
  let r := fun i v => (d v).1 = i ∨ (d v).2 = i
  have he (e) (h : e ∈ E) : (d e).1 ∈ S ∧ (d e).2 ∈ S := (mem_filter.mp h).2
  have hcap (i) (hi : i ∈ S) :
      (E.bipartiteAbove r i).card ≤ min 5 (S.card - 1) :=
    le_min ((card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (h5 i))
      (degree_in_shore d hl hs S E he i hi)
  have hh := (internal_twice d hl S E he).symm.trans_le (sum_le_sum hcap)
  rw [sum_const,smul_eq_mul] at hh
  change E.card + 3 ≤ _
  have hp := card_pos.mpr hS
  by_cases hn : 6 ≤ S.card
  · rw [min_eq_left (by omega)] at hh
    omega
  rw [min_eq_right (by omega)] at hh
  have hl' := hh.trans (Nat.mul_le_mul_right _ (show S.card ≤ 6 by omega))
  omega

include hl hs in
theorem degree_tree_rank [Nonempty I] (hall : Connected d univ)
    (hdeg : ∀ i, (univ.filter fun v => (d v).1 = i ∨ (d v).2 = i).card ≤ 17) :
    ∃ color : I → Fin 3, ∀ A : Finset V,
      ((univ.filter fun v => color (d v).1 = color (d v).2) \ A).card +
        3 * repairRank d ∅ A ≤ 3 * repairRank d ∅ univ := by
  obtain ⟨color,hc⟩ := descent_degree_five d hl hdeg
  exact ⟨color,tree_rank_lower d hall _ (five_degree_shore d hl hs _ hc)⟩

#print axioms degree_tree_rank

end RailBridge
