import RepairLaw
import JointFee

/-!
# Two fixed complementary choices with separate connector costs

A failed price for one color gives a set of paid edges of the other
color. The number of components after the free edges enter gives a
one-sided inequality on the two total prices.
-/

namespace RailBridge

open Finset

variable {V E : Type} [Fintype E] [DecidableEq E] {g : E → V × V}

/-- A uniform lower price on a set of edges pays at least the corresponding rank. -/
theorem rank_cost_le (hall : Connected g univ) (A P : Finset E) (w : E → ℝ)
    (hw : ∀ e, 0 ≤ w e) {d : ℝ} (hd : 0 ≤ d) (hP : ∀ e ∈ P, d ≤ w e) :
    (repairRank g A P : ℝ) * d ≤ fee g w A := by
  obtain ⟨F,hF,hc⟩ := fee_attained (X := A) (w := w) hall
  rw [hc]
  calc
    _ ≤ ((F ∩ P).card : ℝ) * d :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast repair_rank_le hall hF P) hd
    _ = ∑ _e ∈ F ∩ P, d := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ e ∈ F ∩ P, w e := sum_le_sum fun e he => hP e (mem_inter.mp he).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_left fun e _ _ => hw e

variable [Fintype V] [DecidableEq V] [Nonempty V]

theorem rank_cost_bound (hall : Connected g univ) (A : Finset E) (w : E → ℝ)
    (hw : ∀ e, 0 ≤ w e) {a b : ℝ} (ha : 0 ≤ a)
    (h : ∀ P ⊆ Aᶜ, a * repairRank g A P ≤ P.card * b) :
    a * fee g w A ≤ b * ∑ e ∈ Aᶜ, w e := by
  have hp : PartitionBounds (fun _ : Unit => g) (fun _ => A) (fun _ => a)
      (fun e => if e ∈ Aᶜ then b else 0) := by
    intro P f hf
    let Q := P ∩ Aᶜ
    have ht : (univ.image (f ())).card - 1 ≤ repairRank g A Q := by
      apply labels_le_repair_rank hall
      intro e he
      apply hf ()
      by_cases hm : e ∈ A
      · exact .inl hm
      right
      exact fun hP => (he.resolve_left hm) (mem_inter.mpr ⟨hP,mem_compl.mpr hm⟩)
    rw [Fintype.sum_unique,← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast ht) ha).trans (h Q inter_subset_right)
  obtain ⟨F,hF,hc⟩ := joint_fee (fun _ => hall) (fun _ => ha) hp w hw
  simp only [Fintype.sum_unique,ite_mul,zero_mul,sum_ite_mem,univ_inter,← mul_sum] at hc
  exact (mul_le_mul_of_nonneg_left (fee_le hall (hF ())) ha).trans hc

/-- Failure to meet the price bound has a witness inside the other color. -/
theorem rank_witness (hall : Connected g univ) (A : Finset E) (hne : Aᶜ.Nonempty)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (hf : 2/3 * (∑ e, w e) < (∑ e ∈ A, w e) + 2 * fee g w A) :
    ∃ P ⊆ Aᶜ, (2*(P.card : ℝ) - 6*repairRank g A P) * (∑ e ∈ Aᶜ, w e) <
      P.card * ∑ e ∈ A, w e := by
  have ha := sum_nonneg (s := A) fun e _ => hw e
  have hb := sum_nonneg (s := Aᶜ) fun e _ => hw e
  have hsum := sum_add_sum_compl A w
  by_cases h0 : (∑ e ∈ Aᶜ, w e) = 0
  · have hz : fee g w A ≤ 0 := by
      rw [← h0]
      exact fee_le hall (by rwa [union_compl])
    refine ⟨Aᶜ,Subset.rfl,?_⟩
    rw [h0,mul_zero]
    exact mul_pos (by exact_mod_cast card_pos.mpr hne) (by linarith)
  by_contra! h
  have hle := rank_cost_bound (a := 6 * ∑ e ∈ Aᶜ, w e)
    (b := 2 * (∑ e ∈ Aᶜ, w e) - ∑ e ∈ A, w e) hall A w hw (by positivity)
    (fun P hP => by linarith [h P hP])
  have hpos := lt_of_le_of_ne hb (Ne.symm h0)
  have hh : 2 * (∑ e ∈ Aᶜ, w e) - (∑ e ∈ A, w e) < 6 * fee g w A := by linarith
  linarith [mul_lt_mul_of_pos_left hh hpos]

#print axioms rank_witness

end RailBridge
