import RepairRank
import ThirdConnection

/-!
# Repair rank from three-edge cuts

A three-edge cut bound gives a repair rank bound of `2/3` on each edge
in the complement of `S`. A rank bound from a set `F` connects `S ∪ F`.
-/

namespace RailBridge

open Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] [DecidableEq E]
    (g : E → V × V) (S : Finset E)

theorem three_link_rank (hcut : ∀ f : V → Bool, (∃ i j, f i ≠ f j) →
      (∀ e ∈ S, f (g e).1 = f (g e).2) →
      3 ≤ (univ.filter fun e => f (g e).1 ≠ f (g e).2).card) :
    Connected g univ ∧
    ∀ P, (repairRank g S P : ℝ) ≤ ∑ e ∈ P, if e ∈ S then (0 : ℝ) else 2/3 := by
  obtain ⟨T₀, hT₀, _⟩ := cheap_connection g 3 (by norm_num) S hcut (fun _ => 0) (fun _ => le_rfl)
  have hall : Connected g univ := connected_mono hT₀ (subset_univ _)
  refine ⟨hall, fun P => ?_⟩
  let w : E → ℝ := fun e => if e ∈ P \ S then 1 else 0
  have hw : ∀ e, 0 ≤ w e := fun e => by
    dsimp [w]
    split_ifs <;> norm_num
  obtain ⟨T, hT, hcost⟩ := cheap_connection g 3 (by norm_num) S hcut w hw
  have hconn : Connected g ((S ∪ Pᶜ) ∪ (T ∩ (P \ S))) := by
    apply connected_mono hT
    intro e he
    simp only [mem_union, mem_compl, mem_inter, mem_sdiff] at he ⊢
    tauto
  have hfee : (repairRank g S P : ℝ) ≤ ∑ e ∈ T ∩ (P \ S), (1 : ℝ) := by
    rw [repairRank_eq_fee hall S P]
    exact fee_le (w := fun _ => (1 : ℝ)) hall hconn
  have hlhs : (∑ e ∈ T ∩ (P \ S), (1 : ℝ)) = ∑ e ∈ T, w e := by
    dsimp [w]
    rw [← sum_filter, filter_mem_eq_inter]
  have hsumw : (∑ e : E, w e) = ((P \ S).card : ℝ) := by
    dsimp [w]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  have hrhs : (∑ e ∈ P, if e ∈ S then (0 : ℝ) else 2/3) = (2/3 : ℝ) * ((P \ S).card : ℝ) := by
    rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_comm, sdiff_eq_filter]
  have hcoeff : (2 - 2 / (Fintype.card V : ℝ)) / (3 : ℝ) ≤ 2/3 := by
    have hdiv : (0 : ℝ) ≤ 2 / (Fintype.card V : ℝ) := by positivity
    linarith
  have hbound :
      (2 - 2 / (Fintype.card V : ℝ)) / (3 : ℝ) * (∑ e : E, w e) ≤
        ∑ e ∈ P, if e ∈ S then (0 : ℝ) else 2/3 := by
    rw [hsumw, hrhs]
    exact mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _)
  exact (hfee.trans_eq hlhs).trans (hcost.trans hbound)

omit [Fintype V] [DecidableEq V] [Nonempty V] in
theorem connected_by_rank (hall : Connected g univ) (F : Finset E)
    (hf : ∀ P : Finset E, (repairRank g S P : ℝ) ≤ ∑ e ∈ P, if e ∈ F then (1 : ℝ) else 0) :
    Connected g (S ∪ F) := by
  have hle := hf Fᶜ
  have hsum : (∑ e ∈ Fᶜ, if e ∈ F then (1 : ℝ) else 0) = 0 :=
    sum_eq_zero fun e he => if_neg (mem_compl.mp he)
  rw [hsum] at hle
  have hzero : repairRank g S Fᶜ = 0 := by
    exact_mod_cast le_antisymm hle (Nat.cast_nonneg _)
  simpa only [compl_compl] using (repairRank_eq_zero_iff hall S Fᶜ).mp hzero

#print axioms three_link_rank
#print axioms connected_by_rank

end RailBridge
