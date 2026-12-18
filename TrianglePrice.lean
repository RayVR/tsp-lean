import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# The price of the opposite edge

Each triangle has one or more double rails.
A constant charge forces equality in the count.
The rebate pays for the edge opposite the double rail.
-/

namespace RailBridge

open Finset

noncomputable section

variable {I E : Type} [Fintype I] [DecidableEq I]

theorem penalty_price (T : Finset E) (tag : E → I) (R : I → ℝ) (w : E → ℝ)
    (hR : ∀ i, 0 ≤ R i) (hw : ∀ e, 0 ≤ w e) :
    ∃ a : I → ℝ, (∀ i, 0 ≤ a i) ∧
      ∀ D : Finset I, 3 * (∑ i ∈ D, a i) ≤ ∑ i, a i →
        T.card ≤ 3 * (T.filter fun e ↦ tag e ∈ D).card →
        3 * (T.filter fun e ↦ tag e ∈ D).card ≤ T.card ∧
          3 * (∑ i ∈ D, R i) -
              3 * (∑ e ∈ T.filter (fun e ↦ tag e ∈ D), w e) ≤
            (∑ i, R i) - ∑ e ∈ T, w e := by
  let K : ℝ := 1 + ∑ i, R i + 3 * ∑ e ∈ T, w e
  let a : I → ℝ := fun i ↦
    R i + ∑ e ∈ T, if tag e = i then K - w e else 0
  have hRT : 0 ≤ ∑ j, R j := sum_nonneg fun j _ ↦ hR j
  have hwT : 0 ≤ ∑ z ∈ T, w z := sum_nonneg fun z _ ↦ hw z
  have ha (S : Finset I) : ∑ i ∈ S, a i =
      ∑ i ∈ S, R i + K * (T.filter fun e => tag e ∈ S).card -
        ∑ e ∈ T.filter (fun e => tag e ∈ S), w e := by
    dsimp [a]
    rw [sum_add_distrib, sum_comm, add_sub_assoc]
    have hf : (∑ e ∈ T, ∑ i ∈ S, if tag e = i then K - w e else 0) =
        ∑ e ∈ T.filter (fun e => tag e ∈ S), (K - w e) := by
      rw [sum_filter]
      simp
    rw [hf, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_comm (↑_ : ℝ)]
  refine ⟨a, ?_, ?_⟩
  · intro i
    apply add_nonneg (hR i)
    apply sum_nonneg
    intro e he
    split
    · have hwe : w e ≤ ∑ z ∈ T, w z := single_le_sum (fun z _ ↦ hw z) he
      dsimp [K]
      linarith
    · exact le_rfl
  · intro D hmass hcount
    let TD := T.filter fun e ↦ tag e ∈ D
    have hall : (∑ i, a i) =
        (∑ i, R i) + K * T.card - ∑ e ∈ T, w e := by simpa using ha univ
    rw [hall, ha D] at hmass
    change 3 * ((∑ i ∈ D, R i) + K * TD.card - ∑ e ∈ TD, w e) ≤ _ at hmass
    change T.card ≤ 3 * TD.card at hcount
    have hcard : 3 * TD.card ≤ T.card := by
      by_cases he : 3 * TD.card ≤ T.card
      · exact he
      have hstrict : T.card < 3 * TD.card := Nat.lt_of_not_ge he
      have hgap : (T.card : ℝ) + 1 ≤ 3 * (TD.card : ℝ) := by
        exact_mod_cast hstrict
      have hwD : ∑ e ∈ TD, w e ≤ ∑ e ∈ T, w e :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun e _ _ ↦ hw e
      have hRD : 0 ≤ ∑ i ∈ D, R i := sum_nonneg fun i _ ↦ hR i
      have hv := mul_le_mul_of_nonneg_left hgap (show 0 ≤ K by dsimp [K]; linarith)
      dsimp [K] at hmass hv
      linarith
    refine ⟨hcard, ?_⟩
    have hKcancel : (3 : ℝ) * TD.card = T.card := by
      exact_mod_cast hcard.antisymm hcount
    change 3 * (∑ i ∈ D, R i) - 3 * (∑ e ∈ TD, w e) ≤ _
    rw [← hKcancel] at hmass
    linarith only [hmass]

#print axioms penalty_price

end
end RailBridge
