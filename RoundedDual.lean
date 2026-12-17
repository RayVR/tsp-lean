import SubtourDual

/-!
# Conversion of a strict dual certificate to a rounded inequality

A constant shift of the integer objective makes the multiplier
of the total edge count nonnegative.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

theorem rounded_dual (hx : SubtourFeasible x) (hn : 3 ≤ Fintype.card V)
    (c : V → V → ℤ) (B : ℤ) (k : ℕ)
    (y : (Bool ⊕ {S : Finset V // S.Nonempty ∧ S ≠ univ}) → ℕ)
    (hk : 0 < k) (hd : Denominator k x)
    (he : ∀ e : V × V, (k : ℝ) * c e.1 e.2 < ∑ i, (y i : ℝ) * rowEntry i e)
    (ht : (∑ i, (y i : ℝ) * rowLimit i) < (k : ℝ) * B) :
    objective (fun a d => (c a d : ℝ)) x ≤ (B : ℝ) - 1 := by
  obtain ⟨L,hl,hf⟩ := row_list (fun S => y (.inr S))
  let q := y (.inl false)
  let b := y (.inl true) + (k - 1) * q
  have hb : (b : ℝ) = y (.inl true) + ((k : ℝ) - 1) * y (.inl false) := by
    simp [b,q,Nat.cast_sub hk]
  apply integral_support hx hn c B L k q b hk hd hl
  · intro a d
    have hw := he (a,d)
    rw [Fintype.sum_sum_type,Fintype.sum_bool] at hw
    simp only [rowEntry] at hw
    simp only [coeff,add_zero,Nat.cast_add,hb,hf,q]
    linarith
  · rw [Fintype.sum_sum_type,Fintype.sum_bool] at ht
    simp only [rowLimit] at ht
    have heq (S : {S : Finset V // S.Nonempty ∧ S ≠ univ}) :
        ((S.val.card - 1 : ℕ) : ℝ) = (S.val.card : ℝ) - 1 := by
      rw [Nat.cast_sub (card_pos.mpr S.property.1),Nat.cast_one]
    simp only [rhs,sum_const_zero,mul_zero,add_zero,Nat.cast_add,Nat.cast_mul,hb,hf,heq,q]
    linarith

#print axioms rounded_dual
end
end HalfCuts
