import FactorExtraction
import SharpCombCost
import Mathlib.Tactic

namespace FactorGadget

open Finset FractionalCuts

noncomputable section

private theorem TwoFactor.row_sum_nat {V : Type} [Fintype V] [DecidableEq V]
    {y : V → V → ℝ} (hy : TwoFactor y) (a : V) (S : Finset V) :
    ∃ n : ℕ, ∑ b ∈ S, y a b = n := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert b T hb ih =>
      obtain ⟨n, hn⟩ := ih
      rcases hy.entries a b with hzero | hone
      · exact ⟨n, by rw [sum_insert hb, hzero, zero_add, hn]⟩
      · refine ⟨n + 1, ?_⟩
        rw [sum_insert hb, hone, hn]
        push_cast
        ring

private theorem TwoFactor.internal_even {V : Type} [Fintype V] [DecidableEq V]
    {y : V → V → ℝ} (hy : TwoFactor y) (S : Finset V) :
    ∃ n : ℕ, ∑ a ∈ S, ∑ b ∈ S, y a b = 2 * n := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a T ha ih =>
      obtain ⟨m, hm⟩ := hy.row_sum_nat a T
      obtain ⟨n, hn⟩ := ih
      have hsym : (∑ b ∈ T, y b a) = ∑ b ∈ T, y a b := by
        apply Finset.sum_congr rfl
        intro b hb
        exact hy.symm b a
      have hsplit : (∑ b ∈ T, ∑ c ∈ insert a T, y b c) =
          (∑ b ∈ T, y b a) + ∑ b ∈ T, ∑ c ∈ T, y b c := by
        simp_rw [sum_insert ha]
        rw [Finset.sum_add_distrib]
      refine ⟨m + n, ?_⟩
      rw [sum_insert ha, sum_insert ha, hy.diag, zero_add, hm, hsplit, hsym, hm, hn]
      push_cast
      ring

/-- Each cut weight of a simple two-factor is two times a natural number. -/
theorem TwoFactor.cut_even {V : Type} [Fintype V] [DecidableEq V]
    {y : V → V → ℝ} (hy : TwoFactor y) (S : Finset V) :
    ∃ n : ℕ, cutWeight y S = 2 * n := by
  obtain ⟨m,hm⟩ := hy.internal_even S
  have hc := cutWeight_eq_two_mul_card_sub hy.row S
  unfold crossWeight at hc
  rw [hm] at hc
  have hz : 0 ≤ cutWeight y S := sum_nonneg fun a _ => sum_nonneg fun b _ => by
    rcases hy.entries a b with h|h <;> simp [h]
  have hle : m ≤ S.card := by
    exact_mod_cast (show (m : ℝ) ≤ S.card by linarith)
  refine ⟨S.card - m, ?_⟩
  rw [Nat.cast_sub hle]
  linarith

/-- Each simple two-factor pays for an extra unit on an odd number of columns. -/
theorem TwoFactor.sharpCost_odd {I : Type} [Fintype I] [DecidableEq I]
    (ho : Odd (Fintype.card I)) {y : I × Bool → I × Bool → ℝ} (hy : TwoFactor y) :
    3 * (Fintype.card I : ℝ) + 1 ≤ objective sharpCost y := by
  let p := fun i => y (i,true) (i,false)
  have hp : ∑ i, p i ≤ (Fintype.card I : ℝ) := by
    calc
      _ ≤ ∑ _ : I, (1:ℝ) := sum_le_sum fun i _ => by
        rcases hy.entries (i,true) (i,false) with h|h <;> simp [p,h]
      _ = _ := by simp
  have hb : ∑ i, p i ≤ cutWeight y sharpHandle := by
    unfold cutWeight crossWeight sharpHandle
    rw [sum_filter,Fintype.sum_prod_type]
    refine sum_le_sum fun i _ => ?_
    simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, add_zero]
    exact single_le_sum (f := y (i,true)) (fun b _ => by
      rcases hy.entries (i,true) b with h|h <;> simp [h]) (by simp : (i,false) ∈
        (univ.filter fun u : I × Bool => u.2 = true)ᶜ)
  have he (i : I) : cutWeight y (CombGap.column i) = 4 - 2 * p i := by
    have heq : CombGap.column i = {(i,true),(i,false)} := by
      ext ⟨j,b⟩
      cases b <;> simp
    rw [heq,cutWeight_eq_two_mul_card_sub hy.row]
    simp [crossWeight,hy.diag,p,hy.symm (i,false) (i,true)]
    ring
  rw [sharp_price hy.symm]
  simp_rw [he,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  obtain ⟨m,hm⟩ := hy.cut_even sharpHandle
  have h : 2*m+1 ≤ Fintype.card I ∨ Fintype.card I+1 ≤ 2*m := by
    rw [Nat.odd_iff] at ho
    omega
  rcases h with h|h
  · have : (2:ℝ)*m+1 ≤ Fintype.card I := by exact_mod_cast h
    linarith
  · have : (Fintype.card I : ℝ)+1 ≤ 2*m := by exact_mod_cast h
    linarith

#print axioms TwoFactor.cut_even
#print axioms TwoFactor.sharpCost_odd

end
end FactorGadget
