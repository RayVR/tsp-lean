import CutCapacity

/-!
# The probability of a specified row with fixed edge frequencies

Take the symmetric difference with a specified even row.
The empty change then means a copy of that row. The required
frequency of each change is zero, one third or two thirds.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped symmDiff
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {p : E → ℕ} {q r : ℕ} {S A : Finset E}

omit [Fintype V] [DecidableEq V] in
private theorem toggle_rows {n : ℕ} (he : EvenState g S)
    {X : Fin n → Finset E} (hx : ∀ i, EvenState g (X i)) :
    (∀ i, EvenState g (X i ∆ S)) ∧
    ∀ e ∈ S, (∑ i, if e ∈ X i ∆ S then 1 else 0) + (∑ i, if e ∈ X i then 1 else 0) = n := by
  constructor
  · intro i f
    rw [sum_symmDiff,hx i f,he f,zero_add]
  intro e he'
  rw [← sum_add_distrib]
  have hh (i) : (if e ∈ X i ∆ S then 1 else 0) + (if e ∈ X i then 1 else 0) = 1 := by
    by_cases h : e ∈ X i <;> simp [mem_symmDiff,h,he']
  simp [hh]

/-- Reserve q-r copies of S per 3q rows. The right side gives the
remaining rows at a common multiple of these counts. The assumption
on the change frequencies fixes the colors at rates zero and one. -/
theorem row_capacity_iff (hl : ∀ e, (g e).1 ≠ (g e).2) (he : EvenState g S)
    (hp : ∀ e, p e ≤ 3) (hd : ∀ e, (if e ∈ S then 3 - p e else p e) ≤ 2)
    (hq : 0 < q) (hr : r ≤ q) :
    let d (e) := if e ∈ S then 3 - p e else p e
    (∀ U : Finset V,
      let l := ((border g U).filter fun e => d e = 1).card
      let h := ((border g U).filter fun e => d e = 2).card
      (Odd h → 2*q+r ≤ q*l + r*h) ∧ (Even h → 0 < l → 2*q ≤ q*l + r*h)) ↔
    ∃ a : ℕ, 0 < a ∧ ∃ X : Fin ((2*q+r)*a) → Finset E,
      (∀ i, EvenState g (X i)) ∧
      ∀ e, (∑ i, if e ∈ X i then 1 else 0) + (if e ∈ S then a*(q-r) else 0) = a*(q*p e) := by
  intro d
  rw [reserve_changes_iff hl hd hq hr]
  have ht (e a) : a * (q * (3 - p e)) + a * (q * p e) = (2*q+r)*a + a*(q-r) := by
    rw [← mul_add,← mul_add _ (3 - p e),Nat.sub_add_cancel (hp e),Nat.mul_sub_left_distrib]
    have := Nat.mul_le_mul_left a hr
    have ht : a * (q * 3) + a * r = (2*q+r)*a + a*q := by ring
    omega
  constructor
  · rintro ⟨a,ha,X,hx,hf⟩
    obtain ⟨hy,hc⟩ := toggle_rows he hx
    refine ⟨a,ha,_,hy,fun e => ?_⟩
    by_cases hs : e ∈ S
    · specialize hf e
      rw [if_pos hs] at hf ⊢
      have := ht e a
      have := hc e hs
      omega
    simpa [mem_symmDiff,hs] using hf e
  rintro ⟨a,ha,X,hx,hf⟩
  obtain ⟨hy,hc⟩ := toggle_rows he hx
  refine ⟨a,ha,_,hy,fun e => ?_⟩
  by_cases hs : e ∈ S
  · specialize hf e
    rw [if_pos hs] at hf ⊢
    have := ht e a
    have := hc e hs
    omega
  simpa [mem_symmDiff,hs] using hf e

/-- With all live frequencies equal to two thirds, only odd cuts
that miss S limit its probability up to one third. -/
theorem omission_capacity_iff (hl : ∀ e, (g e).1 ≠ (g e).2) (he : EvenState g S)
    (hs : Disjoint S A) (hq : 0 < q) (hr : r ≤ q) :
    (∀ U : Finset V, Disjoint S (border g U) → Odd (border g U \ A).card →
      2*q+r ≤ r * (border g U \ A).card) ↔
    ∃ a : ℕ, 0 < a ∧ ∃ X : Fin ((2*q+r)*a) → Finset E,
      (∀ i, EvenState g (X i)) ∧
      ∀ e, (∑ i, if e ∈ X i then 1 else 0) + (if e ∈ S then a*(q-r) else 0) =
        a * (q * (if e ∈ A then 0 else 2)) := by
  let p (e) : ℕ := if e ∈ A then 0 else 2
  let d (e) := if e ∈ S then 3 - p e else p e
  have hp (e) : p e ≤ 3 := by unfold p; split <;> decide
  have hd (e) : d e ≤ 2 := by
    by_cases hh : e ∈ S
    · simp [d,p,hh,disjoint_left.mp hs hh]
    simp [d,p,hh]
    split <;> decide
  refine Iff.trans ?_ (row_capacity_iff hl he hp hd hq hr)
  have h₁ (U) : ((border g U).filter fun e => d e = 1) = S ∩ border g U := by
    ext e
    by_cases hh : e ∈ S
    · simp [d,p,hh,disjoint_left.mp hs hh]
    by_cases ha : e ∈ A <;> simp [d,p,hh,ha]
  have h₂ (U) (hU : Disjoint S (border g U)) :
      ((border g U).filter fun e => d e = 2) = border g U \ A := by
    ext e
    by_cases hh : e ∈ S
    · simp [disjoint_left.mp hU hh]
    by_cases ha : e ∈ A <;> simp [d,p,hh,ha]
  unfold d p at h₁ h₂
  constructor
  · intro h U
    by_cases hU : Disjoint S (border g U)
    · simp only [h₁,h₂ U hU,disjoint_iff_inter_eq_empty.mp hU,card_empty,mul_zero,zero_add]
      exact ⟨h U hU,fun _ hh => (lt_irrefl _ hh).elim⟩
    have ht := even_inter_border he U
    have hn : 0 < (S ∩ border g U).card := by
      obtain ⟨e,hs',hb⟩ := not_disjoint_iff.mp hU
      exact card_pos.mpr ⟨e,mem_inter.mpr ⟨hs',hb⟩⟩
    have htwo : 2 ≤ (S ∩ border g U).card := by rw [Nat.even_iff] at ht; omega
    have hq' := Nat.mul_le_mul_left q htwo
    simp only [h₁]
    constructor
    · intro ho
      have hr' := Nat.mul_le_mul_left r (Odd.pos ho)
      omega
    intro _ _
    omega
  intro h U hU
  specialize h U
  simp only [h₁,h₂ U hU,disjoint_iff_inter_eq_empty.mp hU,card_empty,mul_zero,zero_add] at h
  exact h.1

/-- Append the prescribed copies to the residual list. The new
list has the original frequencies on every edge. -/
theorem prescribed_rows (hl : ∀ e, (g e).1 ≠ (g e).2) (he : EvenState g S)
    (hs : Disjoint S A) (hq : 0 < q) (hr : r ≤ q)
    (hc : ∀ U : Finset V, Disjoint S (border g U) → Odd (border g U \ A).card →
      2*q+r ≤ r * (border g U \ A).card) :
    ∃ a : ℕ, 0 < a ∧ ∃ X : Fin (3*a) → Finset E, (∀ i, EvenState g (X i)) ∧
      (∀ e, (∑ i, if e ∈ X i then 1 else 0) = a * (if e ∈ A then 0 else 2)) ∧
      (q-r)*a ≤ q * ∑ i, if X i = S then 1 else 0 := by
  obtain ⟨a,ha,X,hx,hf⟩ := (omission_capacity_iff hl he hs hq hr).mp hc
  let T (_ : Fin (a*(q-r))) := S
  refine ⟨a*q,Nat.mul_pos ha hq,?_⟩
  have hlen : 3 * (a*q) = a*(q-r) + (2*q+r)*a := by
    rw [Nat.mul_sub_left_distrib]
    have := Nat.mul_le_mul_left a hr
    have heq : 3 * (a*q) + a*r = a*q + (2*q+r)*a := by ring
    omega
  rw [hlen]
  refine ⟨Fin.append T X,?_,?_,?_⟩
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      rw [Fin.append_left]
      exact he
    intro j
    rw [Fin.append_right]
    exact hx j
  · intro e
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right,T,sum_const,card_univ,Fintype.card_fin,
      smul_eq_mul,mul_ite,mul_one,mul_zero]
    rw [add_comm,hf,mul_assoc]
    simp [mul_ite]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,T,if_true,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  exact (show (q-r)*(a*q) = q*(a*(q-r)) by ring).le.trans
    (Nat.mul_le_mul_left q (Nat.le_add_right _ _))

#print axioms prescribed_rows
#print axioms row_capacity_iff
#print axioms omission_capacity_iff
end
end RailBridge.Paired
