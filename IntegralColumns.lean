import FarkasHeight

/-!
# Integer scales from independent columns

For a matrix with entries in `{−1,0,1}`, the bound on a common denominator
uses only the number of independent columns. The right side can be large.
-/

namespace FractionalCuts
open Finset Matrix
noncomputable section

/-- A nonsingular row minor gives an integer scale for the solution. -/
theorem integral_scale_of_independent {A B : Type} [Fintype A] [Fintype B]
    (D : Matrix A B ℤ) (c : A → ℤ) (w : B → ℝ)
    (hw : ∀ j, 0 ≤ w j)
    (he : D.map (Int.cast : ℤ → ℝ) *ᵥ w = fun i => (c i : ℝ))
    (hli : LinearIndependent ℝ (fun j => fun i => (D i j : ℝ)))
    (hD : ∀ i j, |D i j| ≤ 1) :
    ∃ d : ℕ, 0 < d ∧ d ≤ (Fintype.card B).factorial ∧ d ≤ (Fintype.card A).factorial ∧
      ∀ j, ∃ p : ℕ, (d : ℝ) * w j = p := by
  classical
  let f := Int.castRingHom ℝ
  obtain ⟨row,hinj,hn⟩ := FarkasHeight.exists_nonsingular_row_submatrix (D.map (Int.cast : ℤ → ℝ)) hli
  let M : Matrix B B ℤ := D.submatrix row id
  let b := fun i => c (row i)
  have he' : f.mapMatrix M *ᵥ w = fun i => (b i : ℝ) := funext fun i => congrFun he (row i)
  have hdet : (f.mapMatrix M).det = (M.det : ℝ) := (f.map_det M).symm
  have hne : M.det ≠ 0 := by
    intro hx
    apply hn
    change (f.mapMatrix M).det = 0
    rw [hdet,hx,Int.cast_zero]
  have hbound : M.det.natAbs ≤ (Fintype.card B).factorial := by
    have ha : ∀ i j, |M i j| ≤ (1:ℤ) := fun i j => hD (row i) j
    simpa using FarkasHeight.natAbs_det_le_factorial_mul_pow M 1 ha
  have hc : f.mapMatrix M.adjugate *ᵥ (fun i => (b i : ℝ)) = (M.det : ℝ) • w := by
    rw [← he', f.map_adjugate, Matrix.mulVec_mulVec, Matrix.adjugate_mul, hdet,
      Matrix.smul_mulVec_assoc, Matrix.one_mulVec]
  refine ⟨M.det.natAbs,Int.natAbs_pos.mpr hne,hbound,
    hbound.trans (Nat.factorial_le (Fintype.card_le_of_injective row hinj)),fun j => ?_⟩
  have hm : (((M.adjugate *ᵥ b) j : ℤ) : ℝ) = (M.det : ℝ) * w j := by
    have hf := congrFun hc j
    simpa [f,Matrix.mulVec,dotProduct] using hf
  refine ⟨((M.adjugate *ᵥ b) j).natAbs,?_⟩
  simpa only [Int.cast_natAbs,Int.cast_abs,abs_mul,abs_of_nonneg (hw j)] using
    congrArg abs hm.symm

/-- A solution in the nonnegative cone admits an integer multiple with bounded scale. -/
theorem integral_cone_scale {A B : Type} [Fintype A] [Fintype B]
    (D : Matrix A B ℤ) (c : A → ℤ) (x : B → ℝ)
    (hx : ∀ j, 0 ≤ x j)
    (he : D.map (Int.cast : ℤ → ℝ) *ᵥ x = fun i => (c i : ℝ))
    (hD : ∀ i j, |D i j| ≤ 1) :
    ∃ (d : ℕ) (p : B → ℕ), 0 < d ∧ d ≤ (Fintype.card A).factorial ∧
      D *ᵥ (fun j => (p j : ℤ)) = (d : ℤ) • c := by
  classical
  obtain ⟨w,hw,heq,_,hli⟩ := FarkasHeight.prune_cone_linearIndependent
    (D.map (Int.cast : ℤ → ℝ)) (fun i => (c i : ℝ)) x hx he
  let I := Function.support w
  let M : Matrix A I ℤ := D.submatrix id Subtype.val
  have hsol : M.map (Int.cast : ℤ → ℝ) *ᵥ (fun j => w j.val) = fun i => (c i : ℝ) := by
    funext i
    have h := congrFun heq i
    simp only [Matrix.mulVec,dotProduct,Matrix.map_apply] at h
    rw [← Fintype.sum_subtype_add_sum_subtype (fun j => j ∈ I)] at h
    have hz : ∑ j : {j // j ∉ I}, (D i j : ℝ) * w j = 0 := by
      apply sum_eq_zero
      intro j _
      have : w j = 0 := not_not.mp j.property
      rw [this,mul_zero]
    rw [hz,add_zero] at h
    exact h
  obtain ⟨d,hd,_,hdB,hint⟩ := integral_scale_of_independent M c (fun j => w j.val)
    (fun j => hw j.val) hsol hli (fun i j => hD i j.val)
  have hcount (j : B) : ∃ p : ℕ, (d : ℝ) * w j = p := by
    by_cases hj : w j = 0
    · exact ⟨0,by simp [hj]⟩
    exact hint ⟨j,hj⟩
  choose p hp using hcount
  refine ⟨d,p,hd,hdB,?_⟩
  funext i
  apply Int.cast_injective (α := ℝ)
  have he' := congrFun heq i
  simp only [Matrix.mulVec,dotProduct,Matrix.map_apply] at he'
  simp only [Matrix.mulVec,dotProduct,Int.cast_sum,Int.cast_mul,Int.cast_natCast,
    Pi.smul_apply,smul_eq_mul,← hp,← he',mul_sum]
  exact sum_congr rfl fun _ _ => by ring

#print axioms integral_scale_of_independent
#print axioms integral_cone_scale
end
end FractionalCuts
