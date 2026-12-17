import ThetaSize

namespace ThetaSize

theorem log_ratio_le {t n : ℕ} (ht : 1 ≤ t)
    (hn : Real.exp (Real.exp 1) ≤ (n : ℝ))
    (hsize : n ≤ envelope t ^ envelope t) :
    Real.log n / Real.log (Real.log n) ≤ 1080 * t := by
  let q := envelope t
  have hnpos : 0 < (n : ℝ) := (Real.exp_pos _).trans_le hn
  have hlogLower : Real.exp 1 ≤ Real.log n :=
    (Real.le_log_iff_exp_le hnpos).2 hn
  have hlogPos : 0 < Real.log n := (Real.exp_pos 1).trans_le hlogLower
  have hloglog : 1 ≤ Real.log (Real.log n) :=
    (Real.le_log_iff_exp_le hlogPos).2 hlogLower
  have hdenom : 0 < Real.log (Real.log n) := lt_of_lt_of_le zero_lt_one hloglog
  have hqNat : 0 < q := by simp [q, envelope]
  have hqReal : 0 < (q : ℝ) := by exact_mod_cast hqNat
  have hqOne : (1 : ℝ) < q := by
    have h : 1 < q := by
      simp only [q, envelope]
      omega
    exact_mod_cast h
  have hlogq : 0 < Real.log q := Real.log_pos hqOne
  have hsizeReal : (n : ℝ) ≤ (q : ℝ) ^ q := by
    exact_mod_cast hsize
  have hlogUpper : Real.log n ≤ (q : ℝ) * Real.log q := by
    calc
      Real.log n ≤ Real.log ((q : ℝ) ^ q) := Real.log_le_log hnpos hsizeReal
      _ = (q : ℝ) * Real.log q := Real.log_pow _ _
  have hratio : Real.log n / Real.log (Real.log n) ≤ q := by
    rw [div_le_iff₀ hdenom]
    by_cases hsmall : Real.log n ≤ q
    · calc
        Real.log n ≤ q := hsmall
        _ = q * 1 := by ring
        _ ≤ q * Real.log (Real.log n) :=
          mul_le_mul_of_nonneg_left hloglog hqReal.le
    · have hqLog : Real.log q ≤ Real.log (Real.log n) :=
        Real.log_le_log hqReal (le_of_not_ge hsmall)
      calc
        Real.log n ≤ q * Real.log q := hlogUpper
        _ ≤ q * Real.log (Real.log n) :=
          mul_le_mul_of_nonneg_left hqLog hqReal.le
  calc
    Real.log n / Real.log (Real.log n) ≤ q := hratio
    _ ≤ 1080 * t := by
      have h : q ≤ 1080 * t := by
        simp only [q, envelope]
        omega
      exact_mod_cast h

theorem exp_exp_one_le_64 : Real.exp (Real.exp 1) ≤ 64 := by
  have heTenth : Real.exp (1 / 10 : ℝ) ≤ 10 / 9 := by
    have h := Real.exp_bound_div_one_sub_of_interval
      (x := (1 / 10 : ℝ)) (by norm_num) (by norm_num)
    norm_num at h
    exact h
  have heThree : Real.exp 1 ≤ 3 := by
    calc
      Real.exp 1 = Real.exp ((10 : ℝ) * (1 / 10)) := by norm_num
      _ = Real.exp (1 / 10 : ℝ) ^ 10 := Real.exp_nat_mul _ _
      _ ≤ (10 / 9 : ℝ) ^ 10 := by gcongr
      _ ≤ 3 := by norm_num
  have heQuarter : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
    have h := Real.exp_bound_div_one_sub_of_interval
      (x := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
    norm_num at h
    exact h
  calc
    Real.exp (Real.exp 1) ≤ Real.exp 3 := Real.exp_le_exp.mpr heThree
    _ = Real.exp ((12 : ℝ) * (1 / 4)) := by norm_num
    _ = Real.exp (1 / 4 : ℝ) ^ 12 := Real.exp_nat_mul _ _
    _ ≤ (4 / 3 : ℝ) ^ 12 := by gcongr
    _ ≤ 64 := by norm_num

theorem log_ratio_le_of_64 {t n : ℕ} (ht : 1 ≤ t) (hn : 64 ≤ n)
    (hsize : n ≤ envelope t ^ envelope t) :
    Real.log n / Real.log (Real.log n) ≤ 1080 * t := by
  apply log_ratio_le ht (exp_exp_one_le_64.trans ?_) hsize
  exact_mod_cast hn

theorem exists_bounded_log (t : ℕ) (ht : 1 ≤ t) :
    ∃ (H : Type) (_ : Fintype H) (_ : DecidableEq H)
      (σ : H × Fin (2 * colors t + 1) → H × Fin (2 * colors t + 1)),
      ThetaFrame.Wide (width t) σ ∧
        ThetaFrame.Robust (width t) σ ∧
        64 ≤ cities t (Fintype.card H) ∧
        cities t (Fintype.card H) ≤ envelope t ^ envelope t ∧
        (4 / 3 : ℝ) -
          (4 * height t (Fintype.card H) - 2 : ℕ) / cities t (Fintype.card H) ≤
            1 / (t : ℝ) ∧
        Real.log (cities t (Fintype.card H)) /
            Real.log (Real.log (cities t (Fintype.card H))) ≤ 1080 * t := by
  rcases exists_bounded t ht with
    ⟨H, instF, instD, σ, hwide, hrobust, h64, hsize, herr⟩
  letI : Fintype H := instF
  letI : DecidableEq H := instD
  have hlog := log_ratio_le_of_64 ht h64 hsize
  exact ⟨H, instF, instD, σ, hwide, hrobust, h64, hsize, herr, hlog⟩

#print axioms log_ratio_le
#print axioms exp_exp_one_le_64
#print axioms log_ratio_le_of_64
#print axioms exists_bounded_log

end ThetaSize
