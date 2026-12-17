import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
A polynomial recurrence gives a lower bound for two linear functionals.
-/

namespace DirectedGap

open Polynomial

noncomputable section

private def filterPair : ℕ → Polynomial ℝ × Polynomial ℝ
  | 0 => (1, 1)
  | j + 1 =>
    let pq := filterPair j
    let t := (1 - X) * pq.2 - X * pq.1
    (pq.1 + 2 * t, pq.2 - 2 * X * (pq.2 + pq.1))

private def filterP (j : ℕ) : Polynomial ℝ := (filterPair j).1

private def filterQ (j : ℕ) : Polynomial ℝ := (filterPair j).2

private def filterT (j : ℕ) : Polynomial ℝ := (1 - X) * filterQ j - X * filterP j

private lemma filterP_zero : filterP 0 = 1 := rfl

private lemma filterQ_zero : filterQ 0 = 1 := rfl

private lemma filterP_succ (j : ℕ) : filterP (j + 1) = filterP j + 2 * filterT j := rfl

private lemma filterQ_succ (j : ℕ) :
    filterQ (j + 1) = filterQ j - 2 * X * (filterQ j + filterP j) := rfl

private lemma filter_norm (j : ℕ) :
    X * (filterP j) ^ 2 + (1 - X) * (filterQ j) ^ 2 = 1 := by
  induction j with
  | zero =>
    rw [filterP_zero, filterQ_zero]
    ring
  | succ j ih =>
    calc
      X * (filterP (j + 1)) ^ 2 + (1 - X) * (filterQ (j + 1)) ^ 2
          = X * (filterP j) ^ 2 + (1 - X) * (filterQ j) ^ 2 := by
            rw [filterP_succ, filterQ_succ]
            dsimp [filterT]
            ring
      _ = 1 := ih

private lemma filter_one_sub_T_sq (j : ℕ) :
    1 - (filterT j) ^ 2 = X * (1 - X) * (filterP j + filterQ j) ^ 2 := by
  calc
    1 - (filterT j) ^ 2
        = X * (filterP j) ^ 2 + (1 - X) * (filterQ j) ^ 2 - (filterT j) ^ 2 := by
          rw [filter_norm j]
    _ = X * (1 - X) * (filterP j + filterQ j) ^ 2 := by
          dsimp [filterT]
          ring

private lemma natDegree_one_sub_X_le : (1 - X : Polynomial ℝ).natDegree ≤ 1 := by
  refine le_trans (natDegree_sub_le _ _) ?_
  simp

private lemma natDegree_two_X_le : (2 * X : Polynomial ℝ).natDegree ≤ 1 := by
  refine le_trans (natDegree_mul_le) ?_
  simp

private lemma filterT_natDegree_of_le (j : ℕ)
    (hp : (filterP j).natDegree ≤ j) (hq : (filterQ j).natDegree ≤ j) :
    (filterT j).natDegree ≤ j + 1 := by
  dsimp [filterT]
  refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
  · refine le_trans natDegree_mul_le ?_
    have h1 := natDegree_one_sub_X_le
    omega
  · refine le_trans natDegree_mul_le ?_
    have hX : (X : Polynomial ℝ).natDegree ≤ 1 := by simp
    omega

private lemma filter_natDegree (j : ℕ) :
    (filterP j).natDegree ≤ j ∧ (filterQ j).natDegree ≤ j := by
  induction j with
  | zero =>
    simp [filterP_zero, filterQ_zero]
  | succ j ih =>
    rcases ih with ⟨hp, hq⟩
    have hT := filterT_natDegree_of_le j hp hq
    constructor
    · rw [filterP_succ]
      refine le_trans (natDegree_add_le _ _) (max_le (by omega) ?_)
      refine le_trans natDegree_mul_le ?_
      have h2 : (2 : Polynomial ℝ).natDegree = 0 := natDegree_ofNat 2
      omega
    · rw [filterQ_succ]
      refine le_trans (natDegree_sub_le _ _) (max_le (by omega) ?_)
      refine le_trans natDegree_mul_le ?_
      have h2X := natDegree_two_X_le
      have hsum : (filterQ j + filterP j).natDegree ≤ j :=
        le_trans (natDegree_add_le _ _) (max_le hq hp)
      omega

private lemma filterT_natDegree (j : ℕ) : (filterT j).natDegree ≤ j + 1 :=
  filterT_natDegree_of_le j (filter_natDegree j).1 (filter_natDegree j).2

private lemma filter_eval_zero (j : ℕ) :
    (filterP j).eval 0 = 2 * (j : ℝ) + 1 ∧ (filterQ j).eval 0 = 1 := by
  induction j with
  | zero =>
    simp [filterP_zero, filterQ_zero]
  | succ j ih =>
    rcases ih with ⟨hp, hq⟩
    have hT : (filterT j).eval 0 = 1 := by
      dsimp [filterT]
      simp [hp, hq]
    constructor
    · rw [filterP_succ]
      simp [hp, hT]
      ring
    · rw [filterQ_succ]
      simp [hq]

private lemma filter_step_poly_id (j : ℕ) (a : ℝ) :
    C a * (C ((a + 2) ^ 2) - (filterP (j + 1)) ^ 2) =
      C (a + 2) * (C (a ^ 2) - (filterP j) ^ 2) +
      C (2 * a * (a + 2)) * (1 - (filterT j) ^ 2) +
      C 2 * (filterP j - C a * filterT j) ^ 2 := by
  rw [filterP_succ]
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

private lemma filter_diff_factor (j : ℕ) :
    let a : ℝ := 2 * (j : ℝ) + 1
    let r : Polynomial ℝ := (filterP j - C a * filterT j).divX
    (filterP j - C a * filterT j) ^ 2 = X ^ 2 * r ^ 2 ∧ r.natDegree ≤ j := by
  intro a r
  set p : Polynomial ℝ := filterP j - C a * filterT j
  have h0 : p.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero]
    rcases filter_eval_zero j with ⟨hp, hq⟩
    have hT : (filterT j).eval 0 = 1 := by
      dsimp [filterT]
      simp [hp, hq]
    simp [p, a, hp, hT]
  have hfac : p = X * r := by
    have hdiv := X_mul_divX_add p
    rw [h0, map_zero, add_zero] at hdiv
    exact hdiv.symm
  have hdegp : p.natDegree ≤ j + 1 := by
    have hp := (filter_natDegree j).1
    have hT := filterT_natDegree j
    refine le_trans (natDegree_sub_le _ _) (max_le (by omega) ?_)
    refine le_trans natDegree_mul_le ?_
    have hC : (C a).natDegree = 0 := natDegree_C a
    omega
  constructor
  · rw [hfac]
    ring
  · by_cases hr : r = 0
    · simp [hr]
    · have hXr : (X * r).natDegree = r.natDegree + 1 := by
        rw [natDegree_X_mul hr]
      rw [hfac] at hdegp
      omega

/-- The polynomial filter gives a lower bound of zero at degree `m`. -/
theorem filter_step (m : ℕ) (F G : Polynomial ℝ →ₗ[ℝ] ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hfloor : ∀ p : Polynomial ℝ, p.natDegree ≤ m → 0 ≤ F (p ^ 2) + c * G (X * p ^ 2))
    (hmass : ∀ p : Polynomial ℝ, p.natDegree ≤ m → 0 ≤ G ((1 - X) * p ^ 2))
    (hsq : ∀ p : Polynomial ℝ, p.natDegree ≤ m → 0 ≤ F (X ^ 2 * p ^ 2))
    (hmix : ∀ p : Polynomial ℝ, p.natDegree ≤ m → 0 ≤ F (X * (1 - X) * p ^ 2)) :
    0 ≤ F 1 + (c / (2 * (m : ℝ) + 1) ^ 2) * G 1 := by
  have hFC : ∀ (s : ℝ) (p : Polynomial ℝ), F (C s * p) = s * F p := by
    intro s p
    rw [← smul_eq_C_mul, F.map_smul, smul_eq_mul]
  have hFC1 : ∀ (s : ℝ), F (C s) = s * F 1 := by
    intro s
    simpa using hFC s 1
  have hind : ∀ j : ℕ, j ≤ m → F ((filterP j) ^ 2) ≤ (2 * (j : ℝ) + 1) ^ 2 * F 1 := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [filterP_zero]
    | succ j ih =>
      intro hjm
      have hj : j ≤ m := Nat.le_of_succ_le hjm
      have hih := ih hj
      set a : ℝ := 2 * (j : ℝ) + 1
      have ha : 0 < a := by positivity
      have ha2 : 0 < a + 2 := by positivity
      have hid := congrArg F (filter_step_poly_id j a)
      rw [F.map_add, F.map_add, hFC, hFC, hFC, hFC, F.map_sub, F.map_sub, hFC1, hFC1] at hid
      have hmix_j : 0 ≤ F (1 - (filterT j) ^ 2) := by
        rw [filter_one_sub_T_sq j]
        refine hmix (filterP j + filterQ j) ?_
        rcases filter_natDegree j with ⟨hp, hq⟩
        exact le_trans (natDegree_add_le _ _) (max_le (le_trans hp hj) (le_trans hq hj))
      have hsq_j : 0 ≤ F ((filterP j - C a * filterT j) ^ 2) := by
        rcases filter_diff_factor j with ⟨hfac, hdegr⟩
        rw [hfac]
        exact hsq _ (le_trans hdegr hj)
      have hstep : 0 ≤ a * ((a + 2) ^ 2 * F 1 - F ((filterP (j + 1)) ^ 2)) := by
        rw [hid]
        have h1 : 0 ≤ (a + 2) * (a ^ 2 * F 1 - F ((filterP j) ^ 2)) :=
          mul_nonneg ha2.le (sub_nonneg.mpr hih)
        have h2 : 0 ≤ 2 * a * (a + 2) * F (1 - (filterT j) ^ 2) :=
          mul_nonneg (by positivity) hmix_j
        have h3 : 0 ≤ 2 * F ((filterP j - C a * filterT j) ^ 2) :=
          mul_nonneg (by positivity) hsq_j
        linarith
      have hsub : 0 ≤ (a + 2) ^ 2 * F 1 - F ((filterP (j + 1)) ^ 2) :=
        nonneg_of_mul_nonneg_right hstep ha
      have ha_eq : a + 2 = 2 * ((j + 1 : ℕ) : ℝ) + 1 := by
        dsimp [a]
        push_cast
        ring
      rw [ha_eq] at hsub
      linarith
  have hPm := hind m le_rfl
  have hfl := hfloor (filterP m) (filter_natDegree m).1
  have hms := hmass (filterQ m) (filter_natDegree m).2
  have hG1 : G (X * (filterP m) ^ 2) + G ((1 - X) * (filterQ m) ^ 2) = G 1 := by
    rw [← G.map_add, filter_norm m]
  have hcomb : 0 ≤ (2 * (m : ℝ) + 1) ^ 2 * F 1 + c * G 1 := by
    have hcm : 0 ≤ c * G ((1 - X) * (filterQ m) ^ 2) := mul_nonneg hc hms
    nlinarith
  have hpos : (0 : ℝ) < (2 * (m : ℝ) + 1) ^ 2 := by positivity
  have hdiv :
      0 ≤ ((2 * (m : ℝ) + 1) ^ 2 * F 1 + c * G 1) / (2 * (m : ℝ) + 1) ^ 2 :=
    div_nonneg hcomb hpos.le
  have heq :
      ((2 * (m : ℝ) + 1) ^ 2 * F 1 + c * G 1) / (2 * (m : ℝ) + 1) ^ 2 =
        F 1 + (c / (2 * (m : ℝ) + 1) ^ 2) * G 1 := by
    have hne : (2 * (m : ℝ) + 1) ^ 2 ≠ 0 := hpos.ne'
    field_simp [hne]
    ring
  linarith

end

#print axioms filter_step

end DirectedGap
