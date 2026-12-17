import Mathlib.Tactic

/-!
This file shows the upper bound of `2` for the product of `k ^ 2 / |k ^ 2 - j ^ 2|`.
The proof splits each term into `k / |k - j|` and `k / (k + j)`.
Each product is equal to a ratio of factorials.
A binomial inequality gives the last bound.
-/

namespace DirectedGap

private theorem prod_erase_eq_div (d j : ℕ) (hj : 1 ≤ j) (hd : j ≤ d) :
    (∏ k ∈ (Finset.Icc 1 d).erase j, (k : ℝ)) = (d.factorial : ℝ) / (j : ℝ) := by
  have hj_mem : j ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨hj, hd⟩
  have hmul : (j : ℝ) * (∏ k ∈ (Finset.Icc 1 d).erase j, (k : ℝ)) = (d.factorial : ℝ) := by
    rw [Finset.mul_prod_erase (Finset.Icc 1 d) (fun k : ℕ => (k : ℝ)) hj_mem]
    rw [← Nat.Ico_succ_right, ← Nat.cast_prod, Finset.prod_Ico_id_eq_factorial]
  have hj_ne : (j : ℝ) ≠ 0 := by positivity
  exact eq_div_of_mul_eq hj_ne (by simpa [mul_comm] using hmul)

private theorem prod_div_abs_sub (d j : ℕ) (hj : 1 ≤ j) (hd : j ≤ d) :
    (∏ k ∈ (Finset.Icc 1 d).erase j, ((k : ℝ) / |(k : ℝ) - (j : ℝ)|)) =
      (d.factorial : ℝ) / ((j.factorial : ℝ) * ((d - j).factorial : ℝ)) := by
  have hsplit :
      (Finset.Icc 1 d).erase j = Finset.Ico 1 j ∪ Finset.Ico (j + 1) (d + 1) := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.Ico 1 j) (Finset.Ico (j + 1) (d + 1)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Ico] at hk1 hk2
    omega
  have hleft :
      (∏ k ∈ Finset.Ico 1 j, |(k : ℝ) - (j : ℝ)|) = ((j - 1).factorial : ℝ) := by
    have hcongr :
        (∏ k ∈ Finset.Ico 1 j, |(k : ℝ) - (j : ℝ)|) =
          (∏ k ∈ Finset.Ico 1 j, ((j - k : ℕ) : ℝ)) := by
      refine Finset.prod_congr rfl ?_
      intro k hk
      have hkj : k ≤ j := by
        simp only [Finset.mem_Ico] at hk
        omega
      rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hkj)), neg_sub, Nat.cast_sub hkj]
    rw [hcongr, ← Nat.cast_prod]
    have hrefl := Finset.prod_Ico_reflect (fun m : ℕ => m) 1 (m := j) (n := j) (by omega)
    have h1 : j + 1 - j = 1 := by omega
    have h2 : j + 1 - 1 = (j - 1) + 1 := by omega
    rw [h1, h2] at hrefl
    rw [hrefl, Finset.prod_Ico_id_eq_factorial]
  have hright :
      (∏ k ∈ Finset.Ico (j + 1) (d + 1), |(k : ℝ) - (j : ℝ)|) = ((d - j).factorial : ℝ) := by
    have hcongr :
        (∏ k ∈ Finset.Ico (j + 1) (d + 1), |(k : ℝ) - (j : ℝ)|) =
          (∏ k ∈ Finset.Ico (j + 1) (d + 1), ((k - j : ℕ) : ℝ)) := by
      refine Finset.prod_congr rfl ?_
      intro k hk
      have hjk : j ≤ k := by
        simp only [Finset.mem_Ico] at hk
        omega
      rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hjk)), Nat.cast_sub hjk]
    rw [hcongr, ← Nat.cast_prod]
    have hshift := Finset.prod_Ico_add (fun m : ℕ => m - j) 1 (d - j + 1) j
    have h1 : 1 + j = j + 1 := by omega
    have h2 : d - j + 1 + j = d + 1 := by omega
    rw [h1, h2] at hshift
    rw [← hshift]
    have hsub : (∏ x ∈ Finset.Ico 1 (d - j + 1), (j + x - j)) = (d - j).factorial := by
      simp only [Nat.add_sub_cancel_left]
      exact Finset.prod_Ico_id_eq_factorial (d - j)
    rw [hsub]
  have hden :
      (∏ k ∈ (Finset.Icc 1 d).erase j, |(k : ℝ) - (j : ℝ)|) =
        ((j - 1).factorial : ℝ) * ((d - j).factorial : ℝ) := by
    rw [hsplit, Finset.prod_union hdisj, hleft, hright]
  have hj_fac : (j : ℝ) * ((j - 1).factorial : ℝ) = (j.factorial : ℝ) := by
    exact_mod_cast Nat.mul_factorial_pred (by omega : j ≠ 0)
  rw [Finset.prod_div_distrib, prod_erase_eq_div d j hj hd, hden, div_div, ← mul_assoc, hj_fac]

private theorem prod_div_add (d j : ℕ) (hj : 1 ≤ j) (hd : j ≤ d) :
    (∏ k ∈ (Finset.Icc 1 d).erase j, ((k : ℝ) / ((k : ℝ) + (j : ℝ)))) =
      2 * (d.factorial : ℝ) * (j.factorial : ℝ) / ((d + j).factorial : ℝ) := by
  have hj_mem : j ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨hj, hd⟩
  have hden_nat :
      2 * j * j.factorial * (∏ k ∈ (Finset.Icc 1 d).erase j, (k + j)) = (d + j).factorial := by
    have herase :
        (j + j) * (∏ k ∈ (Finset.Icc 1 d).erase j, (k + j)) =
          ∏ k ∈ Finset.Icc 1 d, (k + j) :=
      Finset.mul_prod_erase (Finset.Icc 1 d) (fun k : ℕ => k + j) hj_mem
    have hshift :
        (∏ k ∈ Finset.Icc 1 d, (k + j)) = ∏ k ∈ Finset.Ico (j + 1) (d + j + 1), k := by
      rw [← Nat.Ico_succ_right]
      have hcomm :
          (∏ k ∈ Finset.Ico 1 (d + 1), (k + j)) = ∏ k ∈ Finset.Ico 1 (d + 1), (j + k) := by
        refine Finset.prod_congr rfl ?_
        intro k _
        exact add_comm k j
      rw [hcomm, Finset.prod_Ico_add (fun m : ℕ => m) 1 (d + 1) j]
      have h1 : 1 + j = j + 1 := by omega
      have h2 : d + 1 + j = d + j + 1 := by omega
      rw [h1, h2]
    have hcons :
        j.factorial * (∏ k ∈ Finset.Ico (j + 1) (d + j + 1), k) = (d + j).factorial := by
      rw [← Finset.prod_Ico_id_eq_factorial j, ← Finset.prod_Ico_id_eq_factorial (d + j)]
      exact Finset.prod_Ico_consecutive (fun m : ℕ => m) (by omega) (by omega)
    calc
      2 * j * j.factorial * (∏ k ∈ (Finset.Icc 1 d).erase j, (k + j))
          = j.factorial * ((j + j) * (∏ k ∈ (Finset.Icc 1 d).erase j, (k + j))) := by ring
      _ = j.factorial * (∏ k ∈ Finset.Icc 1 d, (k + j)) := by rw [herase]
      _ = j.factorial * (∏ k ∈ Finset.Ico (j + 1) (d + j + 1), k) := by rw [hshift]
      _ = (d + j).factorial := hcons
  have hden_real :
      2 * (j : ℝ) * (j.factorial : ℝ) * (∏ k ∈ (Finset.Icc 1 d).erase j, ((k : ℝ) + (j : ℝ))) =
        ((d + j).factorial : ℝ) := by
    have hcast :
        (∏ k ∈ (Finset.Icc 1 d).erase j, ((k : ℝ) + (j : ℝ))) =
          ((∏ k ∈ (Finset.Icc 1 d).erase j, (k + j) : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl ?_
      intro k _
      exact (Nat.cast_add k j).symm
    rw [hcast]
    exact_mod_cast hden_nat
  have hden_ne : (∏ k ∈ (Finset.Icc 1 d).erase j, ((k : ℝ) + (j : ℝ))) ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hden_real
    have hpos : (0 : ℝ) < ((d + j).factorial : ℝ) := by positivity
    linarith
  have hj_ne : (j : ℝ) ≠ 0 := by positivity
  have hfac_ne : ((d + j).factorial : ℝ) ≠ 0 := by positivity
  rw [Finset.prod_div_distrib, prod_erase_eq_div d j hj hd]
  rw [div_div, div_eq_div_iff (mul_ne_zero hj_ne hden_ne) hfac_ne]
  rw [← hden_real]
  ring

private theorem factorial_sq_le_mul (d j : ℕ) (hd : j ≤ d) :
    d.factorial ^ 2 ≤ (d - j).factorial * (d + j).factorial := by
  have hmid : (2 * d).choose (d + j) ≤ (2 * d).choose d := by
    simpa [Nat.mul_div_right d (by decide : 0 < 2)] using Nat.choose_le_middle (d + j) (2 * d)
  have hpos : 0 < (2 * d).choose (d + j) := Nat.choose_pos (by omega)
  have h1 : (2 * d).choose (d + j) * (d + j).factorial * (d - j).factorial = (2 * d).factorial := by
    have hsub : 2 * d - (d + j) = d - j := by omega
    simpa [hsub] using Nat.choose_mul_factorial_mul_factorial (n := 2 * d) (k := d + j) (by omega)
  have h2 : (2 * d).choose d * d.factorial * d.factorial = (2 * d).factorial := by
    have hsub : 2 * d - d = d := by omega
    simpa [hsub] using Nat.choose_mul_factorial_mul_factorial (n := 2 * d) (k := d) (by omega)
  have hmul :
      (2 * d).choose (d + j) * (d.factorial ^ 2) ≤
        (2 * d).choose (d + j) * ((d - j).factorial * (d + j).factorial) := by
    calc
      (2 * d).choose (d + j) * (d.factorial ^ 2)
          ≤ (2 * d).choose d * (d.factorial ^ 2) := Nat.mul_le_mul_right _ hmid
      _ = (2 * d).choose d * d.factorial * d.factorial := by ring
      _ = (2 * d).factorial := h2
      _ = (2 * d).choose (d + j) * (d + j).factorial * (d - j).factorial := h1.symm
      _ = (2 * d).choose (d + j) * ((d - j).factorial * (d + j).factorial) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hpos

/-- The product of `k ^ 2 / |k ^ 2 - j ^ 2|` for `1 ≤ k ≤ d` with `k ≠ j` is `≤ 2`. -/
theorem square_denominator (d j : ℕ) (hj : 1 ≤ j) (hd : j ≤ d) :
    (∏ k ∈ (Finset.Icc 1 d).erase j, ((k : ℝ) ^ 2 / |(k : ℝ) ^ 2 - (j : ℝ) ^ 2|)) ≤ 2 := by
  have hfactor :
      (∏ k ∈ (Finset.Icc 1 d).erase j, ((k : ℝ) ^ 2 / |(k : ℝ) ^ 2 - (j : ℝ) ^ 2|)) =
        (∏ k ∈ (Finset.Icc 1 d).erase j, ((k : ℝ) / |(k : ℝ) - (j : ℝ)|)) *
          (∏ k ∈ (Finset.Icc 1 d).erase j, ((k : ℝ) / ((k : ℝ) + (j : ℝ)))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro k _
    have habs :
        |(k : ℝ) ^ 2 - (j : ℝ) ^ 2| = |(k : ℝ) - (j : ℝ)| * ((k : ℝ) + (j : ℝ)) := by
      have hsq : (k : ℝ) ^ 2 - (j : ℝ) ^ 2 = ((k : ℝ) - (j : ℝ)) * ((k : ℝ) + (j : ℝ)) := by ring
      rw [hsq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + (j : ℝ))]
    rw [habs, div_mul_div_comm, sq]
  rw [hfactor, prod_div_abs_sub d j hj hd, prod_div_add d j hj hd]
  have hbound_real :
      (d.factorial : ℝ) ^ 2 ≤ ((d - j).factorial : ℝ) * ((d + j).factorial : ℝ) := by
    exact_mod_cast factorial_sq_le_mul d j hd
  have hsimp :
      (d.factorial : ℝ) / ((j.factorial : ℝ) * ((d - j).factorial : ℝ)) *
          (2 * (d.factorial : ℝ) * (j.factorial : ℝ) / ((d + j).factorial : ℝ)) =
        2 * ((d.factorial : ℝ) ^ 2 / (((d - j).factorial : ℝ) * ((d + j).factorial : ℝ))) := by
    have hj_ne : (j.factorial : ℝ) ≠ 0 := by positivity
    have hsub_ne : ((d - j).factorial : ℝ) ≠ 0 := by positivity
    have hadd_ne : ((d + j).factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rw [hsimp]
  have hden_pos : (0 : ℝ) < ((d - j).factorial : ℝ) * ((d + j).factorial : ℝ) := by positivity
  have hratio : (d.factorial : ℝ) ^ 2 / (((d - j).factorial : ℝ) * ((d + j).factorial : ℝ)) ≤ 1 :=
    (div_le_one hden_pos).mpr hbound_real
  linarith

#print axioms square_denominator

end DirectedGap
