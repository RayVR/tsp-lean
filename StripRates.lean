import RoundRates

/-!
Arithmetic bounds give strip widths, linear Sherali-Adams levels, and square-root
sum-of-squares levels for all large vertex counts.
One ratio inequality applies to the Euclidean tour and path bounds.
-/

namespace StripGap

/-- The width bound and the small error bound give the strict ratio inequality
for each ratio between `1` and `3 / 2`. -/
private theorem ratio_bound {W n b : ℕ} {α η ε C L : ℝ}
    (hα_lo : 1 ≤ α) (hα_hi : α ≤ 3 / 2)
    (hη_pos : 0 < η) (hη_le_ε : η ≤ ε) (hη_le_one : η ≤ 1)
    (hW : 12 < η * (W : ℝ)) (hn_pos : (0 : ℝ) < (n : ℝ))
    (hb_bound : 28 * ((W : ℝ) + 1) * (b : ℝ) < η * (n : ℝ))
    (hC0 : 0 ≤ C) (hC : C ≤ (n : ℝ) + 2 * (2 * (W : ℝ) + 1) * (b : ℝ))
    (hL : (W : ℝ) * α * (n : ℝ) ≤ ((W : ℝ) + 2) * (L + 4 * (b : ℝ)) + 6 * (n : ℝ)) :
    (α - ε) * C < L := by
  have hW_nonneg : (0 : ℝ) ≤ (W : ℝ) := Nat.cast_nonneg W
  have hb_nonneg : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hW2_pos : (0 : ℝ) < (W : ℝ) + 2 := by linarith
  have h2αn : 2 * α * (n : ℝ) ≤ 3 * (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hα_hi hn_pos.le
    linarith
  have hL_scaled :
      ((W : ℝ) + 2) * α * (n : ℝ) - 9 * (n : ℝ) - 4 * ((W : ℝ) + 2) * (b : ℝ) ≤
        ((W : ℝ) + 2) * L := by
    linarith
  have hC_step1 : (α - ε) * C ≤ (α - η) * C :=
    mul_le_mul_of_nonneg_right (by linarith) hC0
  have hC_step2 :
      (α - η) * C ≤ (α - η) * ((n : ℝ) + 2 * (2 * (W : ℝ) + 1) * (b : ℝ)) :=
    mul_le_mul_of_nonneg_left hC (by linarith)
  have hC_b :
      (α - η) * (2 * (2 * (W : ℝ) + 1) * (b : ℝ)) ≤
        (3 / 2) * (2 * (2 * (W : ℝ) + 1) * (b : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hC_bound :
      (α - ε) * C ≤ (α - η) * (n : ℝ) + (6 * (W : ℝ) + 3) * (b : ℝ) := by
    linarith
  have hC_scaled :
      ((W : ℝ) + 2) * ((α - ε) * C) ≤
        ((W : ℝ) + 2) * α * (n : ℝ) - η * ((W : ℝ) + 2) * (n : ℝ) +
          ((W : ℝ) + 2) * ((6 * (W : ℝ) + 3) * (b : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hC_bound hW2_pos.le
    linarith
  have hterm_n : 9 * (n : ℝ) < (3 / 4) * η * ((W : ℝ) + 2) * (n : ℝ) := by
    have hW2 : 9 < (3 / 4) * (η * ((W : ℝ) + 2)) := by linarith
    have hmul := mul_lt_mul_of_pos_right hW2 hn_pos
    linarith
  have hterm_b :
      ((W : ℝ) + 2) * ((6 * (W : ℝ) + 7) * (b : ℝ)) <
        (1 / 4) * η * ((W : ℝ) + 2) * (n : ℝ) := by
    have hb1 : (6 * (W : ℝ) + 7) * (b : ℝ) ≤ 7 * ((W : ℝ) + 1) * (b : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hb_nonneg
    have hb2 : (6 * (W : ℝ) + 7) * (b : ℝ) < (1 / 4) * η * (n : ℝ) := by linarith
    have hmul := mul_lt_mul_of_pos_left hb2 hW2_pos
    linarith
  have hstrict : ((W : ℝ) + 2) * ((α - ε) * C) < ((W : ℝ) + 2) * L := by
    linarith
  exact lt_of_mul_lt_mul_left hstrict hW2_pos.le

/-- For each positive error bound, all large vertex counts have a positive strip width
and a positive rate.
These values give joint Sherali-Adams and sum-of-squares levels for the tour and path
bounds. -/
theorem levels (ε : ℝ) (hε : 0 < ε) :
    ∃ (W : ℕ) (δ : ℝ), 0 < W ∧ 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ t d : ℕ, 2 * W ≤ n ∧ 44 * t + 64 ≤ n ∧ 1 ≤ d ∧ 4 * (97 * d + 22) ^ 2 + 5 * (97 * d + 22) ≤ t ∧
        δ * (n : ℝ) ≤ t ∧ δ * (n : ℝ) ≤ (d : ℝ) ^ 2 ∧
        ∀ (h b : ℕ) (C L : ℝ), 3 ≤ h → b ≤ 44 * t + 56 →
          0 ≤ C → C ≤ (n : ℝ) + 2 * (2 * (W : ℝ) + 1) * b →
          (n = b + 3 * (h - 1) → 4 * (W : ℝ) * ((h : ℝ) + 1) ≤ ((W : ℝ) + 2) * (L + 2 * b) →
            (4 / 3 - ε) * C < L) ∧
          (n = b + 2 * (h - 1) → 3 * (W : ℝ) * (h : ℝ) ≤ ((W : ℝ) + 2) * (L + 2 * b) →
            (3 / 2 - ε) * C < L) := by
  let η : ℝ := min ε 1
  have hη_pos : 0 < η := lt_min hε zero_lt_one
  have hη_le_ε : η ≤ ε := min_le_left ε 1
  have hη_le_one : η ≤ 1 := min_le_right ε 1
  obtain ⟨W, hW_gt⟩ := exists_nat_gt (12 / η)
  have hW_pos_real : (0 : ℝ) < (W : ℝ) := lt_trans (by positivity) hW_gt
  have hW_pos : 0 < W := Nat.cast_pos.mp hW_pos_real
  have hW_mul : 12 < η * (W : ℝ) := by
    have hmul := (div_lt_iff₀ hη_pos).mp hW_gt
    linarith only [hmul]
  have hden_pos : (0 : ℝ) < 28 * ((W : ℝ) + 1) := by positivity
  have hβ_pos : 0 < η / (28 * ((W : ℝ) + 1)) := div_pos hη_pos hden_pos
  obtain ⟨δ, hδ_pos, N0, hN0⟩ := RoundRates.exists_levels (η / (28 * ((W : ℝ) + 1))) hβ_pos
  refine ⟨W, δ, hW_pos, hδ_pos, max N0 (2 * W), ?_⟩
  intro n hn
  have h2W : 2 * W ≤ n := le_trans (le_max_right N0 (2 * W)) hn
  have hn0 : N0 ≤ n := le_trans (le_max_left N0 (2 * W)) hn
  obtain ⟨t, d, h44, hd1, hsos, hδt, hδd, herr⟩ := hN0 n hn0
  refine ⟨t, d, h2W, h44, hd1, hsos, hδt, hδd, ?_⟩
  intro h b C L hh hb_nat hC0 hC
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hb_real : (b : ℝ) ≤ 44 * (t : ℝ) + 56 := by exact_mod_cast hb_nat
  have hb_lt_div : (b : ℝ) < η * (n : ℝ) / (28 * ((W : ℝ) + 1)) := by
    have hstep :
        η / (28 * ((W : ℝ) + 1)) * ((n : ℝ) - 1) < η / (28 * ((W : ℝ) + 1)) * (n : ℝ) :=
      mul_lt_mul_of_pos_left (by linarith) hβ_pos
    have heq :
        η / (28 * ((W : ℝ) + 1)) * (n : ℝ) = η * (n : ℝ) / (28 * ((W : ℝ) + 1)) := by ring
    linarith
  have hb_bound : 28 * ((W : ℝ) + 1) * (b : ℝ) < η * (n : ℝ) := by
    have hmul := (lt_div_iff₀ hden_pos).mp hb_lt_div
    linarith only [hmul]
  have hWb : (0 : ℝ) ≤ (W : ℝ) * (b : ℝ) := by positivity
  have hb_nonneg : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  constructor
  · intro hn_eq hL
    have h3h_nat : n + 3 = b + 3 * h := by omega
    have h3h_real : (n : ℝ) + 3 = (b : ℝ) + 3 * (h : ℝ) := by exact_mod_cast h3h_nat
    have hW_eq : (W : ℝ) * (4 / 3) * ((n : ℝ) - (b : ℝ) + 6) = 4 * (W : ℝ) * ((h : ℝ) + 1) := by
      have h1 : (n : ℝ) - (b : ℝ) + 6 = 3 * ((h : ℝ) + 1) := by linarith
      rw [h1]
      ring
    have hL_common :
        (W : ℝ) * (4 / 3) * (n : ℝ) ≤ ((W : ℝ) + 2) * (L + 4 * (b : ℝ)) + 6 * (n : ℝ) := by
      linarith
    exact ratio_bound (by norm_num) (by norm_num) hη_pos hη_le_ε hη_le_one hW_mul hn_pos hb_bound
      hC0 hC hL_common
  · intro hn_eq hL
    have h2h_nat : n + 2 = b + 2 * h := by omega
    have h2h_real : (n : ℝ) + 2 = (b : ℝ) + 2 * (h : ℝ) := by exact_mod_cast h2h_nat
    have hW_eq : (W : ℝ) * (3 / 2) * ((n : ℝ) - (b : ℝ) + 2) = 3 * (W : ℝ) * (h : ℝ) := by
      have h1 : (n : ℝ) - (b : ℝ) + 2 = 2 * (h : ℝ) := by linarith
      rw [h1]
      ring
    have hL_common :
        (W : ℝ) * (3 / 2) * (n : ℝ) ≤ ((W : ℝ) + 2) * (L + 4 * (b : ℝ)) + 6 * (n : ℝ) := by
      linarith
    exact ratio_bound (by norm_num) (by norm_num) hη_pos hη_le_ε hη_le_one hW_mul hn_pos hb_bound
      hC0 hC hL_common

#print axioms levels

end StripGap
