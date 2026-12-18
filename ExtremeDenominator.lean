import TightExtreme
import FarkasHeight

/-!
# Denominators of extreme triple tensors

Each extreme triple tensor has one factorially bounded denominator.
-/

namespace FractionalCuts

open Finset Set Matrix

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private abbrev Coord (V : Type) := V × V × V

private abbrev ZeroCoord (U : V → V → V → ℝ) :=
  {t : Coord V // U t.1 t.2.1 t.2.2 = 0}

private abbrev TightSet (U : V → V → V → ℝ) :=
  {S : Finset V // 2 ≤ S.card ∧ S ≠ univ ∧
    tripleMass U S = 2 * ((S.card : ℝ) - 2)}

private abbrev Row (U : V → V → V → ℝ) :=
  (((Coord V ⊕ Coord V) ⊕ (V × V)) ⊕ V) ⊕ (ZeroCoord U ⊕ TightSet U)

private def delta (s t : Coord V) : ℤ := if t = s then 1 else 0

private def equations (U : V → V → V → ℝ) : Matrix (Row U) (Coord V) ℤ
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl s))), t =>
      delta s t - delta (s.1, s.2.2, s.2.1) t
  | Sum.inl (Sum.inl (Sum.inl (Sum.inr s))), t =>
      delta s t - delta (s.2.1, s.1, s.2.2) t
  | Sum.inl (Sum.inl (Sum.inr (i, j))), t => delta (i, j, j) t
  | Sum.inl (Sum.inr i), t => if t.1 = i then 1 else 0
  | Sum.inr (Sum.inl s), t => delta s.1 t
  | Sum.inr (Sum.inr S), t =>
      if t.1 ∈ S.1 ∧ t.2.1 ∈ S.1 ∧ t.2.2 ∈ S.1 then 1 else 0

private def rightSide (U : V → V → V → ℝ) : Row U → ℤ
  | Sum.inl (Sum.inl _) => 0
  | Sum.inl (Sum.inr _) => 2
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr S) => 2 * (S.1.card - 2)

private def castReal {m n : Type} (A : Matrix m n ℤ) : Matrix m n ℝ :=
  fun i j => A i j

private theorem sum_delta (s : Coord V) (x : Coord V → ℝ) :
    ∑ t, (delta s t : ℝ) * x t = x s := by
  classical
  simp [delta]

private theorem sum_first (i : V) (x : Coord V → ℝ) :
    ∑ t, (if t.1 = i then (1 : ℝ) else 0) * x t =
      ∑ j, ∑ l, x (i, j, l) := by
  rw [Fintype.sum_prod_type]
  simp
  rw [Fintype.sum_prod_type]

private theorem sum_inside (S : Finset V) (x : Coord V → ℝ) :
    ∑ t, (if t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S then (1 : ℝ) else 0) * x t =
      ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, x (i, j, l) := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  calc
    _ = ∑ i, if i ∈ S then ∑ j, if j ∈ S then ∑ l, if l ∈ S then x (i, j, l) else 0 else 0 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ S
      · simp only [hi, true_and, if_true, Int.cast_one, one_mul, Int.cast_zero, zero_mul]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j ∈ S <;> simp [hj]
      · simp [hi]
    _ = _ := by simp only [← Finset.sum_filter, Finset.filter_univ_mem]

private theorem equations_bound (U : V → V → V → ℝ) :
    ∀ r t, |equations U r t| ≤ 1 := by
  intro r t
  rcases r with (((s | s) | ⟨i, j⟩) | i) | (s | S)
  all_goals simp only [equations]
  all_goals try unfold delta
  all_goals split_ifs <;> norm_num

private theorem tensor_solves {U : V → V → V → ℝ} (hU : TripleWeights U) :
    castReal (equations U) *ᵥ (fun t => U t.1 t.2.1 t.2.2) =
      fun r : Row U => (rightSide U r : ℝ) := by
  funext r
  rcases r with (((s | s) | ⟨i, j⟩) | i) | (s | S)
  · simp only [castReal, equations, rightSide, Matrix.mulVec, dotProduct, Int.cast_sub,
      sub_mul, Finset.sum_sub_distrib]
    rw [sum_delta, sum_delta, hU.arms]
    simp
  · simp only [castReal, equations, rightSide, Matrix.mulVec, dotProduct, Int.cast_sub,
      sub_mul, Finset.sum_sub_distrib]
    rw [sum_delta, sum_delta, hU.centers]
    simp
  · simp only [castReal, equations, rightSide, Matrix.mulVec, dotProduct]
    rw [sum_delta, hU.diag]
    simp
  · simp only [castReal, equations, rightSide, Matrix.mulVec, dotProduct]
    push_cast
    rw [sum_first]
    simpa only [used] using hU.degree i
  · simp only [castReal, equations, rightSide, Matrix.mulVec, dotProduct]
    rw [sum_delta, s.2]
    simp
  · simp only [castReal, equations, rightSide, Matrix.mulVec, dotProduct]
    push_cast
    rw [sum_inside]
    simpa only [tripleMass] using S.2.2.2

private theorem kernel_zero
    (hU : U ∈ Set.extremePoints ℝ {W | TripleWeights W})
    {D : Coord V → ℝ} (hD : castReal (equations U) *ᵥ D = 0) : D = 0 := by
  have hr (r : Row U) : (castReal (equations U) *ᵥ D) r = 0 := by
    rw [hD]
    rfl
  have harms : ∀ i j l, D (i, j, l) = D (i, l, j) := by
    intro i j l
    have h := hr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (i, j, l)))))
    simp only [castReal, equations, Matrix.mulVec, dotProduct, Int.cast_sub, sub_mul,
      Finset.sum_sub_distrib] at h
    rw [sum_delta, sum_delta] at h
    linarith
  have hcenters : ∀ i j l, D (i, j, l) = D (j, i, l) := by
    intro i j l
    have h := hr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (i, j, l)))))
    simp only [castReal, equations, Matrix.mulVec, dotProduct, Int.cast_sub, sub_mul,
      Finset.sum_sub_distrib] at h
    rw [sum_delta, sum_delta] at h
    linarith
  have hdiag : ∀ i j, D (i, j, j) = 0 := by
    intro i j
    have h := hr (Sum.inl (Sum.inl (Sum.inr (i, j))))
    simp only [castReal, equations, Matrix.mulVec, dotProduct] at h
    rwa [sum_delta] at h
  have hdegree : ∀ i, ∑ j, ∑ l, D (i, j, l) = 0 := by
    intro i
    have h := hr (Sum.inl (Sum.inr i))
    simp only [castReal, equations, Matrix.mulVec, dotProduct] at h
    push_cast at h
    rwa [sum_first] at h
  have hsupport : ∀ i j l, U i j l = 0 → D (i, j, l) = 0 := by
    intro i j l hz
    have h := hr (Sum.inr (Sum.inl ⟨(i, j, l), hz⟩))
    simp only [castReal, equations, Matrix.mulVec, dotProduct] at h
    rwa [sum_delta] at h
  have htight : ∀ S : Finset V, 2 ≤ S.card → S ≠ univ →
      tripleMass U S = 2 * ((S.card : ℝ) - 2) →
      tripleMass (fun i j l => D (i, j, l)) S = 0 := by
    intro S hs hp heq
    have h := hr (Sum.inr (Sum.inr ⟨S, hs, hp, heq⟩))
    simp only [castReal, equations, Matrix.mulVec, dotProduct] at h
    push_cast at h
    rw [sum_inside] at h
    simpa only [tripleMass] using h
  have hz := extreme_tripleWeights_perturbation_zero hU harms hcenters hdiag hdegree
    hsupport htight
  funext t
  have ht := congrFun (congrFun (congrFun hz t.1) t.2.1) t.2.2
  simpa using ht

private theorem columns_independent
    (hU : U ∈ Set.extremePoints ℝ {W | TripleWeights W}) :
    LinearIndependent ℚ (fun t : Coord V => fun r : Row U =>
      FarkasHeight.castIntMatrix (equations U) r t) := by
  classical
  by_contra hli
  obtain ⟨c, hc, t₀, ht₀⟩ := Fintype.not_linearIndependent_iff.mp hli
  let D : Coord V → ℝ := fun t => (c t : ℝ)
  have hAD : castReal (equations U) *ᵥ D = 0 := by
    funext r
    have hr := congrFun hc r
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hr
    have hrR : ∑ x, (c x : ℝ) * (equations U r x : ℝ) = 0 := by
      exact_mod_cast hr
    simp only [Matrix.mulVec, dotProduct, castReal, D, Pi.zero_apply]
    simpa only [mul_comm] using hrR
  have hzero := kernel_zero hU hAD
  have ht := congrFun hzero t₀
  simp only [D, Pi.zero_apply, Rat.cast_eq_zero] at ht
  exact ht₀ ht

private theorem cramer_cast_real {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℤ) (v : n → ℤ) (j : n) :
    (castReal M).cramer (fun i => (v i : ℝ)) j = (M.cramer v j : ℝ) := by
  rw [Matrix.cramer_apply, Matrix.cramer_apply]
  have hupd : (castReal M).updateCol j (fun i => (v i : ℝ)) =
      castReal (M.updateCol j v) := by
    ext i l
    by_cases hl : l = j
    · subst l
      simp [castReal]
    · simp [castReal, Matrix.updateCol_ne hl]
  rw [hupd]
  simpa only [castReal] using ((Int.castRingHom ℝ).map_det (M.updateCol j v)).symm

/-- Extreme triple tensors have a common denominator bounded by `(n³)!`. -/
theorem extreme_tripleWeights_denominator
    {U : V → V → V → ℝ}
    (hU : U ∈ Set.extremePoints ℝ {W | TripleWeights W}) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ (Fintype.card V ^ 3).factorial ∧
      ∀ i j l, ∃ m : ℕ, 3 * (q : ℝ) * U i j l = m := by
  classical
  let A : Matrix (Row U) (Coord V) ℤ := equations U
  let Aq : Matrix (Row U) (Coord V) ℚ := FarkasHeight.castIntMatrix A
  have hli : LinearIndependent ℚ (fun t : Coord V => fun r : Row U => Aq r t) :=
    columns_independent hU
  obtain ⟨row, _, hdet⟩ := FarkasHeight.exists_nonsingular_row_submatrix Aq hli
  let M : Matrix (Coord V) (Coord V) ℤ := A.submatrix row id
  let b : Coord V → ℤ := fun t => rightSide U (row t)
  let x : Coord V → ℝ := fun t => U t.1 t.2.1 t.2.2
  have hMdet : M.det ≠ 0 := by
    intro hz
    apply hdet
    have hcast : (Aq.submatrix row id).det = (M.det : ℚ) := by
      change (FarkasHeight.castIntMatrix (A.submatrix row id)).det =
        ((A.submatrix row id).det : ℚ)
      simpa [FarkasHeight.castIntMatrix] using
        ((Int.castRingHom ℚ).map_det (A.submatrix row id)).symm
    rw [hcast]
    rw [hz]
    norm_num
  have hmul : castReal M *ᵥ x = fun t => (b t : ℝ) := by
    funext t
    have h := congrFun (tensor_solves hU.1) (row t)
    exact h
  have hcramer : (M.det : ℝ) • x = (castReal M).cramer (fun t => (b t : ℝ)) := by
    have hdetcast : (castReal M).det = (M.det : ℝ) := by
      simpa [castReal] using ((Int.castRingHom ℝ).map_det M).symm
    rw [← hdetcast]
    rw [← hmul, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul, Matrix.smul_mulVec_assoc, Matrix.one_mulVec]
  let q : ℕ := M.det.natAbs
  have hq : 1 ≤ q := Int.natAbs_pos.mpr hMdet
  have hbound : q ≤ (Fintype.card V ^ 3).factorial := by
    have hentry : ∀ i j, |M i j| ≤ (1 : ℤ) := fun i j => equations_bound U (row i) j
    have hb := FarkasHeight.natAbs_det_le_factorial_mul_pow M 1 hentry
    simpa [q, M, Coord, Fintype.card_prod, pow_succ, mul_assoc] using hb
  refine ⟨q, hq, hbound, fun i j l => ?_⟩
  let t : Coord V := (i, j, l)
  have ht := congrFun hcramer t
  rw [cramer_cast_real M b t] at ht
  simp only [Pi.smul_apply, smul_eq_mul, x] at ht
  change (M.det : ℝ) * U i j l = (M.cramer b t : ℝ) at ht
  have hnonneg : 0 ≤ U i j l := hU.1.nonneg i j l
  have habs : (q : ℝ) * U i j l = (M.cramer b t).natAbs := by
    have hdetabs : (q : ℝ) = |(M.det : ℝ)| := by
      simp only [q, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hnumabs : (((M.cramer b t).natAbs : ℕ) : ℝ) = |(M.cramer b t : ℝ)| := by
      simp only [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have ha := congrArg abs ht
    rw [abs_mul, abs_of_nonneg hnonneg] at ha
    rw [hdetabs, hnumabs]
    exact ha
  refine ⟨3 * (M.cramer b t).natAbs, ?_⟩
  push_cast
  nlinarith

#print axioms extreme_tripleWeights_denominator

end

end FractionalCuts
