import Mathlib.Tactic

/-!
The layer count controls the relaxation order.
The scale of the base metric controls the unit penalty on the copies.
-/

namespace DirectedGap

/-- Choose constants before the number of copies is known. -/
theorem price_constants {E : Type} [Fintype E] (π : Equiv.Perm E)
    {ρ X C : ℝ} (hgap : ρ * X < C) :
    ∃ B A : ℕ, 8 ≤ B ∧ π ^ B = 1 ∧ 1 ≤ A ∧
      ρ * ((A:ℝ) * ((1 + 64/(B:ℝ)) * X) + 1) < (A:ℝ) * C + 1 := by
  obtain ⟨b,hb⟩ := exists_nat_gt (64 * ρ * X / (C - ρ * X))
  let B := orderOf π * (b+8)
  have hBle : b+8 ≤ B := by
    have h := Nat.mul_le_mul_right (b+8) (orderOf_pos π)
    simpa [B] using h
  have hB : 8 ≤ B := by omega
  have hpow : π ^ B = 1 := by rw [show B = _ from rfl,pow_mul,pow_orderOf_eq_one,one_pow]
  have hd : 0 < C - ρ * X := sub_pos.mpr hgap
  have hb' := (div_lt_iff₀ hd).mp hb
  have hbB : (b:ℝ) < B := by exact_mod_cast (show b < B by omega)
  have hB' : 0 < (B:ℝ) := by exact_mod_cast (show 0 < B by omega)
  have ht : ρ * ((1+64/(B:ℝ)) * X) < C := by
    have hu : 64 * ρ * X / (B:ℝ) < C - ρ * X :=
      (div_lt_iff₀ hB').mpr (hb'.trans (by rw [mul_comm]; gcongr))
    rw [show ρ * ((1+64/(B:ℝ)) * X) = ρ * X + 64 * ρ * X / (B:ℝ) by ring]
    linarith only [hu]
  obtain ⟨a,ha⟩ := exists_nat_gt ((ρ - 1) / (C - ρ*((1+64/(B:ℝ))*X)))
  have ha' := (div_lt_iff₀ (sub_pos.mpr ht)).mp ha
  refine ⟨B,a+1,hB,hpow,by omega,?_⟩
  push_cast
  linarith

theorem expected_scale {M n total X ρ C q : ℝ} {A B D : ℕ}
    (hρ : 0 ≤ ρ) (hX : 0 ≤ X) (hq : 0 ≤ q) (hn : 0 < n) (hM : 0 < M)
    (hMdef : M = (A:ℝ) * n)
    (hprice : ρ * ((A:ℝ) * ((1 + 64/(B:ℝ)) * X) + 1) < (A:ℝ) * C + 1)
    (htotal : total ≤ D * X) (hmean : (D:ℝ) * q ≤ 1 + 64/(B:ℝ)) :
    ρ * (M * total * q + n) < M * C + n := by
  have h : total * q ≤ (1 + 64/(B:ℝ))*X := by
    calc
      _ ≤ D * X * q := mul_le_mul_of_nonneg_right htotal hq
      _ = (D:ℝ) * q * X := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hmean hX
  have ht := mul_le_mul_of_nonneg_left h hM.le
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add_right
    (by rw [mul_assoc]; exact ht : M * total * q ≤ M * ((1 + 64/(B:ℝ))*X)) n) hρ) ?_
  rw [hMdef]
  linarith only [mul_lt_mul_of_pos_right hprice hn]

#print axioms price_constants
#print axioms expected_scale

end DirectedGap
