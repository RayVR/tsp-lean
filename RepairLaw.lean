import RepairPack
import JoinRank
import CutFee

/-!
# An exact integral partition test

Each state can use a different graph. One list of capacities limits the
number of states that use each edge for a repair.
-/

namespace RailBridge

open Finset

noncomputable section

variable {I V E : Type} [Fintype I] [Fintype E] [DecidableEq E]
    {g : I → E → V × V} {S : I → Finset E} {b : E → ℕ}

/-- Count the states that use the edge. -/
def copies (F : I → Finset E) (e : E) : ℕ :=
  ∑ i, if e ∈ F i then 1 else 0

omit [Fintype E] in
theorem copies_sum (F : I → Finset E) (P : Finset E) :
    (∑ e ∈ P, copies F e) = ∑ i, (F i ∩ P).card := by
  unfold copies
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, filter_mem_eq_inter, inter_comm]
  simp

theorem repair_rank_le {e : E → V × V} (hall : Connected e univ)
    {s F : Finset E} (hc : Connected e (s ∪ F)) (P : Finset E) :
    repairRank e s P ≤ (F ∩ P).card := by
  have hconn : Connected e ((s ∪ Pᶜ) ∪ (F ∩ P)) := by
    apply connected_mono hc
    intro x hx
    simp only [mem_union, mem_compl, mem_inter] at hx ⊢
    tauto
  have hle := fee_le (w := fun _ => 1) hall hconn
  rw [← repairRank_eq_fee hall] at hle
  simpa using hle

variable [Fintype V] [DecidableEq V] [Nonempty V]

omit [Nonempty V] [DecidableEq V] in
theorem labels_le_repair_rank {Y : Type} [DecidableEq Y] {e : E → V × V}
    (hall : Connected e univ) {s P : Finset E}
    (h : V → Y) (hh : ∀ a, a ∈ s ∨ a ∉ P → h (e a).1 = h (e a).2) :
    (univ.image h).card - 1 ≤ repairRank e s P := by
  obtain ⟨D, hD, hcost⟩ := fee_attained (w := fun _ => 1) (X := s ∪ Pᶜ) hall
  have heq : repairRank e s P = D.card := by
    rw [← repairRank_eq_fee hall] at hcost
    simpa using hcost
  rw [heq]
  exact connected_rank hD h fun a ha => hh a (by simpa using ha)

theorem repair_rank_labels {e : E → V × V} (hall : Connected e univ) (s P : Finset E) :
    ∃ h : V → V, (∀ a, a ∈ s ∨ a ∉ P → h (e a).1 = h (e a).2) ∧
      (univ.image h).card - 1 = repairRank e s P := by
  have hc : Connected e ((s ∪ Pᶜ) ∪ univ) := connected_mono hall subset_union_right
  obtain ⟨F, _, hF, h, hh, hcard⟩ := cutFee_small_completion (s ∪ Pᶜ) univ hc
  have hlabel (a : E) (ha : a ∈ s ∨ a ∉ P) : h (e a).1 = h (e a).2 :=
    hh a (by simpa using ha)
  refine ⟨h, hlabel, le_antisymm ?_ ?_⟩
  · exact labels_le_repair_rank hall h hlabel
  · have hle := fee_le (w := fun _ => 1) hall hF
    rw [← repairRank_eq_fee hall] at hle
    have : repairRank e s P ≤ F.card := by simpa using hle
    omega

theorem repair_counts_iff (hall : ∀ i, Connected (g i) univ) :
    (∀ (P : Finset E) (h : I → V → V),
      (∀ i e, e ∈ S i ∨ e ∉ P → h i (g i e).1 = h i (g i e).2) →
      (∑ i, ((univ.image (h i)).card - 1)) ≤ ∑ e ∈ P, b e) ↔
    ∃ F : I → Finset E, (∀ i, Connected (g i) (S i ∪ F i)) ∧
      ∀ e, copies F e ≤ b e := by
  constructor
  · intro h
    apply repair_pack hall
    intro P
    choose f hf hr using fun i => repair_rank_labels (hall i) (S i) P
    simpa only [hr] using h P f hf
  · rintro ⟨F, hF, hb⟩ P h hh
    calc
      _ ≤ ∑ i, (F i ∩ P).card :=
        sum_le_sum fun i _ => connected_rank_on (hF i) (h i) (hh i)
      _ = ∑ e ∈ P, copies F e := (copies_sum F P).symm
      _ ≤ _ := sum_le_sum fun e _ => hb e

#print axioms repair_rank_labels
#print axioms repair_counts_iff

end
end RailBridge
