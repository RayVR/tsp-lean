import CapacityInterval
import RepairLaw

/-!
# Minimum repairs with specified lower and upper limits

Each state has its own free edges. Count the minimum repairs in all states together.
An upper limit applies on a set. The lower limit applies on its complement.
-/

namespace RailBridge

open Finset

variable {E I V : Type} [Fintype E] [DecidableEq E] [Fintype I]

theorem repair_interval_iff {g : I → E → V × V} (hall : ∀ i, Connected (g i) univ)
    (S : I → Finset E) (b u : E → ℕ) :
    let r := fun P => ∑ i, repairRank (g i) (S i) P
    ((∀ e, b e ≤ u e) ∧ (∀ P, r P ≤ ∑ e ∈ P, u e) ∧
      (∀ P, r P + (∑ e ∈ Pᶜ, b e) ≤ r univ)) ↔
    ∃ F : I → Finset E,
      (∀ i, Connected (g i) (S i ∪ F i)) ∧
      (∀ i, (F i).card = repairRank (g i) (S i) univ) ∧
      (∀ e, b e ≤ copies F e) ∧ (∀ e, copies F e ≤ u e) := by
  intro r
  constructor
  · rintro ⟨hbu,hu,hb⟩
    have hr (P Q) : r P + r Q ≤ r (P ∪ Q) + r (P ∩ Q) := by
      simp only [r,← sum_add_distrib]
      exact sum_le_sum fun i _ => repairRank_supermodular (hall i) _ _ _
    obtain ⟨x,hx,hx',hfit,ht⟩ := capacity_interval r hr b u hbu hu hb
    obtain ⟨F,hf,hc⟩ := repair_pack (b := x) (S := S) hall hfit
    have h₁ (i) (_ : i ∈ univ) : repairRank (g i) (S i) univ ≤ (F i).card := by
      simpa using repair_rank_le (hall i) (hf i) univ
    have h₂ (e) (_ : e ∈ univ) : copies F e ≤ x e := hc e
    have ha : r univ ≤ ∑ i, (F i).card := sum_le_sum h₁
    have hb' : (∑ i, (F i).card) = ∑ e, copies F e := by simp [copies_sum]
    have hd : (∑ e, copies F e) ≤ ∑ e, x e := sum_le_sum h₂
    have he := (sum_eq_sum_iff_of_le h₁).mp
      (le_antisymm ha (hb'.le.trans (hd.trans ht.le)))
    have hu' := (sum_eq_sum_iff_of_le h₂).mp
      (le_antisymm hd (ht.le.trans (ha.trans hb'.le)))
    exact ⟨F,hf,fun i => (he i (mem_univ _)).symm,
      fun e => (hx e).trans_eq (hu' e (mem_univ _)).symm,
      fun e => (h₂ e (mem_univ _)).trans (hx' e)⟩
  rintro ⟨F,hf,hc,hb,hu⟩
  have h (P) : r P ≤ ∑ e ∈ P, copies F e := by
    rw [copies_sum]
    exact sum_le_sum fun i _ => repair_rank_le (hall i) (hf i) P
  refine ⟨fun e => (hb e).trans (hu e),
    fun P => (h P).trans (sum_le_sum fun e _ => hu e),fun P => ?_⟩
  have hh := add_le_add (h P) (sum_le_sum (s := Pᶜ) fun e _ => hb e)
  rw [sum_add_sum_compl] at hh
  simpa [copies_sum,hc,r] using hh

#print axioms repair_interval_iff

end RailBridge
