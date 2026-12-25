import PortPrices
import EulerColumns

/-!
# The two choices for a set of changes on one Euler circuit

Fix the labels where the two incident counts at each visit have odd sum.
Only the initial color remains free. For each color the least cost is
the price of its single edges plus twice the price of a completion.
-/

namespace RailBridge.Chords

open Finset Subdivision.LineCore

variable {I : Type} [Fintype I] [DecidableEq I] {R : Equiv.Perm (I × Bool)}
    {U : I → I × Bool → ZMod 2}

omit [DecidableEq I] in
theorem Single.connected (hr : Single R) : Connected (edge R) univ := by
  intro z hz i j
  exact hr (fun p => z p.1) (fun p => hz p (mem_univ _)) (i,false) (j,false)

/-- The cost for one of the two initial colors. -/
noncomputable def switchCost (R : Equiv.Perm (I × Bool)) (U : I → I × Bool → ZMod 2)
    (w : I × Bool → ℝ) (D : Finset I) (b : ZMod 2) : ℝ :=
  let A := part R (code U D) b
  (∑ p ∈ A, w p) + 2 * fee (edge R) w A

private theorem two_bits (a c b : ZMod 2) :
    ((if a = b then 1 else 0) + (if c = b then 1 else 0)) % 2 =
    if a - c = 1 then (1 : ℕ) else 0 := by
  revert a c b
  decide

theorem switch_bit (hU : Columns R U) (D : Finset I) (b : ZMod 2) (p : I × Bool) :
    portBit R (fun q => if q ∈ part R (code U D) b then 1 else 0) p =
      if p.1 ∈ D then 1 else 0 := by
  simp only [portBit,part,mem_filter,mem_univ,true_and,Equiv.apply_symm_apply,
    two_bits,code_step hU]
  split <;> simp

/-- The set of changes determines the odd edges up to color interchange. -/
theorem switch_choice [Nonempty I] (hr : Single R) (hU : Columns R U)
    (a : I × Bool → ℕ) (D : Finset I)
    (ha : ∀ p, portBit R a p = if p.1 ∈ D then 1 else 0) :
    ∃ b : ZMod 2, ∀ p, a p % 2 = if p ∈ part R (code U D) b then 1 else 0 := by
  let p₀ := (Classical.arbitrary I,false)
  let y := code U D (R p₀)
  let b := if a p₀ % 2 = 1 then y else y+1
  let f := fun p => if p ∈ part R (code U D) b then 1 else (0 : ℕ)
  have ht (p) : a p % 2 = f p ↔ a (R p) % 2 = f (R p) := by
    have h := (ha (R p)).trans (switch_bit hU D b (R p)).symm
    change portBit R a (R p) = portBit R f (R p) at h
    rw [portBit,portBit,Equiv.symm_apply_apply] at h
    have hb (q) : f q ≤ 1 := by unfold f; split <;> decide
    have := hb p
    have := hb (R p)
    omega
  have h₀ : a p₀ % 2 = f p₀ := by
    by_cases he : a p₀ % 2 = 1
    · simp [f,b,he,part,y]
    have hz : a p₀ % 2 = 0 := by omega
    simp [f,b,hz,part,y]
  refine ⟨b,fun p => ?_⟩
  have h := hr (fun q => decide (a q % 2 = f q)) (fun q => by simp only [ht q]) p p₀
  simpa only [h₀,decide_true,decide_eq_true_eq] using h

theorem switch_lower [Nonempty I] (hR : ∀ p, p.1 ≠ (R p).1) (hr : Single R)
    (hU : Columns R U) (w : I × Bool → ℝ) (hw : ∀ p, 0 ≤ w p) (a : I × Bool → ℕ)
    (he : ∀ i, Even (∑ e ∈ incident R i, a e))
    (hc : Connected (edge R) (univ.filter fun p => 0 < a p)) :
    ∃ (D : Finset I) (b : ZMod 2), (∀ i, portBit R a (i,false) = if i ∈ D then 1 else 0) ∧
      switchCost R U w D b ≤ ∑ p, (a p : ℝ) * w p := by
  let D := univ.filter fun i => portBit R a (i,false) = 1
  have hbit (p : I × Bool) : portBit R a p = if p.1 ∈ D then 1 else 0 := by
    obtain ⟨i,t⟩ := p
    have hu := (even_iff_bits hR a i).mp (he i)
    simp only [D,mem_filter,mem_univ,true_and]
    unfold portBit at *
    cases t <;> split <;> omega
  obtain ⟨b,hb⟩ := switch_choice hr hU a D hbit
  let A := part R (code U D) b
  let F := univ.filter fun p => 2 ≤ a p
  have hh : Connected (edge R) (A ∪ F) := by
    apply connected_mono hc
    intro p hp
    by_cases ha : p ∈ A
    · exact mem_union_left _ ha
    have hv : a p % 2 = 0 := (hb p).trans (if_neg ha)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by have := (mem_filter.mp hp).2; omega⟩)
  refine ⟨D,b,fun i => hbit (i,false),?_⟩
  calc
    _ ≤ (∑ p ∈ A, w p) + 2 * ∑ p ∈ F, w p := by
      unfold switchCost
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (fee_le hr.connected hh) (by norm_num))
    _ ≤ _ := by
      rw [show A = univ.filter (fun p => p ∈ A) by ext; simp, sum_filter]
      unfold F
      rw [sum_filter,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun p _ => ?_
      have hv : a p % 2 = if p ∈ A then 1 else 0 := hb p
      have hp := hw p
      have hnum : (if p ∈ A then 1 else 0 : ℕ) + 2 * (if 2 ≤ a p then 1 else 0) ≤ a p := by
        split_ifs at * <;> omega
      have hreal := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hnum) hp
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ite,Nat.cast_one,Nat.cast_ofNat,
        Nat.cast_zero,add_mul,mul_assoc,ite_mul,one_mul,zero_mul] using hreal

/-- A minimum completion suffices. A repeated single edge can be omitted
from the completion because the price is nonnegative. -/
theorem switch_upper (hR : ∀ p, p.1 ≠ (R p).1) (hr : Single R)
    (hU : Columns R U) (w : I × Bool → ℝ) (hw : ∀ p, 0 ≤ w p)
    (D : Finset I) (b : ZMod 2) :
    ∃ a : I × Bool → ℕ, (∀ i, Even (∑ e ∈ incident R i, a e)) ∧
      Connected (edge R) (univ.filter fun p => 0 < a p) ∧ (∀ p, a p ≤ 2) ∧
      (∀ i, portBit R a (i,false) = if i ∈ D then 1 else 0) ∧
      (∑ p, (a p : ℝ) * w p) ≤ switchCost R U w D b := by
  let A := part R (code U D) b
  obtain ⟨F,hF,hfee⟩ := fee_attained (X := A) (w := w) hr.connected
  let a (p) : ℕ := if p ∈ A then 1 else if p ∈ F then 2 else 0
  have ha (p) : portBit R a p = if p.1 ∈ D then 1 else 0 := by
    rw [← switch_bit hU D b p]
    change portBit R a p = portBit R (fun e => if e ∈ A then 1 else 0) p
    simp only [portBit,a]
    split_ifs <;> decide
  refine ⟨a,fun i => (even_iff_bits hR _ i).mpr ?_,?_,?_,fun i => ha (i,false),?_⟩
  · rw [ha,ha]
  · apply connected_mono hF
    intro p hp
    rw [mem_filter]
    refine ⟨mem_univ p,?_⟩
    rcases mem_union.mp hp with h|h <;> simp [a,h]
    split <;> decide
  · intro p
    unfold a
    split_ifs <;> decide
  change _ ≤ (∑ p ∈ A, w p) + 2 * fee (edge R) w A
  rw [hfee,show A = univ.filter (fun p => p ∈ A) by ext; simp,sum_filter,
    show F = univ.filter (fun p => p ∈ F) by ext; simp,sum_filter,
    mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  by_cases h : p ∈ A <;> by_cases h' : p ∈ F <;> simp [a,h,h']
  linarith [hw p]

#print axioms switch_lower
#print axioms switch_upper

end RailBridge.Chords
