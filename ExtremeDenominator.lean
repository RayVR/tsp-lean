import TightExtreme
import IntegralColumns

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

/-- Each extreme tensor has a common denominator bounded by `(n³)!`. -/
theorem extreme_tripleWeights_denominator
    {U : V → V → V → ℝ}
    (hU : U ∈ Set.extremePoints ℝ {W | TripleWeights W}) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ (Fintype.card V ^ 3).factorial ∧
      ∀ i j l, ∃ m : ℕ, 3 * (q : ℝ) * U i j l = m := by
  classical
  let D := equations U
  have hli : LinearIndependent ℝ (fun t => fun r => (D r t : ℝ)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro w hw t
    have h0 : castReal (equations U) *ᵥ w = 0 := by
      funext r
      simpa [castReal,Matrix.mulVec,dotProduct,Finset.sum_apply,mul_comm,D] using congrFun hw r
    exact congrFun (kernel_zero hU h0) t
  obtain ⟨q,hq,hbound,_,hint⟩ := integral_scale_of_independent D (rightSide U)
    (fun t => U t.1 t.2.1 t.2.2) (fun _ => hU.1.nonneg _ _ _)
    (tensor_solves hU.1) hli (equations_bound U)
  refine ⟨q,hq,?_,fun i j l => ?_⟩
  · simpa [Coord,Fintype.card_prod,pow_succ,mul_assoc] using hbound
  obtain ⟨m,hm⟩ := hint (i,j,l)
  exact ⟨3*m,by rw [mul_assoc]; push_cast; exact congrArg (fun x : ℝ => 3*x) hm⟩

#print axioms extreme_tripleWeights_denominator

end

end FractionalCuts
