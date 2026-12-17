import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Matrix variance bound

Three positive semidefinite bounds for the matrix `center K o`.
-/

namespace MatrixVariance

open scoped Matrix

/-- The centered matrix at `o`. -/
def center {T : Type} (K : Matrix T T ℝ) (o : T) : Matrix T T ℝ :=
  Matrix.of fun i j => K i j - K i o * K o j

private theorem center_isHermitian {T : Type}
    (K : Matrix T T ℝ) (o : T) (hK : K.IsHermitian) :
    (center K o).IsHermitian := by
  ext i j
  have hij : K j i = K i j := by simpa using congrFun (congrFun hK i) j
  have hjo : K j o = K o j := by simpa using congrFun (congrFun hK o) j
  have hoi : K o i = K i o := by simpa using congrFun (congrFun hK i) o
  simp [center, hij, hjo, hoi, mul_comm]

private theorem quad_sub_center {T : Type} [Fintype T]
    (K : Matrix T T ℝ) (o : T) (hK : K.IsHermitian) (y : T → ℝ) :
    y ⬝ᵥ (K - center K o) *ᵥ y = ((K *ᵥ y) o) ^ 2 := by
  have hsym : ∀ i : T, K i o = K o i := fun i => by
    simpa using congrFun (congrFun hK o) i
  calc
    y ⬝ᵥ (K - center K o) *ᵥ y
        = ∑ i : T, y i * ∑ j : T, (K i o * K o j) * y j := by
          simp [dotProduct, Matrix.mulVec, center]
    _ = ∑ i : T, (y i * K i o) * ∑ j : T, K o j * y j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
    _ = (∑ i : T, y i * K i o) * (∑ j : T, K o j * y j) := by
          rw [← Finset.sum_mul]
    _ = (∑ i : T, K o i * y i) * (∑ j : T, K o j * y j) := by
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hsym i, mul_comm]
    _ = ((K *ᵥ y) o) ^ 2 := by
          simp [Matrix.mulVec, dotProduct, sq]

private theorem quad_center_eq {T : Type} [Fintype T] [DecidableEq T]
    (K : Matrix T T ℝ) (o : T) (hK : K.IsHermitian) (h1 : K o o = 1) (y : T → ℝ) :
    let a : ℝ := (K *ᵥ y) o
    let e : T → ℝ := Pi.single o (1 : ℝ)
    let z : T → ℝ := y - a • e
    z ⬝ᵥ K *ᵥ z = y ⬝ᵥ (center K o) *ᵥ y := by
  intro a e z
  have hsym : ∀ i : T, K i o = K o i := fun i => by
    simpa using congrFun (congrFun hK o) i
  have heKy : e ⬝ᵥ K *ᵥ y = a := by
    simp [e, a]
  have hyKe : y ⬝ᵥ K *ᵥ e = a := by
    calc
      y ⬝ᵥ K *ᵥ e = ∑ i : T, y i * K i o := by
        simp [e, dotProduct, Matrix.mulVec_single_one]
      _ = ∑ i : T, K o i * y i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsym i, mul_comm]
      _ = a := by
        simp [a, Matrix.mulVec, dotProduct]
  have heKe : e ⬝ᵥ K *ᵥ e = 1 := by
    simpa [e, Matrix.mulVec_single_one] using h1
  have hz : z ⬝ᵥ K *ᵥ z = y ⬝ᵥ K *ᵥ y - a ^ 2 := by
    have hexpand : z ⬝ᵥ K *ᵥ z =
        y ⬝ᵥ K *ᵥ y - a * (y ⬝ᵥ K *ᵥ e) - a * (e ⬝ᵥ K *ᵥ y) + a * (a * (e ⬝ᵥ K *ᵥ e)) := by
      simp only [z, e, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    rw [hexpand, hyKe, heKy, heKe]
    ring
  have hsub : y ⬝ᵥ K *ᵥ y - y ⬝ᵥ (center K o) *ᵥ y = a ^ 2 := by
    have h := quad_sub_center K o hK y
    simpa [Matrix.sub_mulVec, dotProduct_sub, a] using h
  linarith

/-- The matrix `center K o` is positive semidefinite. -/
theorem center_posSemidef {T : Type} [Fintype T] [DecidableEq T]
    (K : Matrix T T ℝ) (o : T) (hK : K.PosSemidef) (h1 : K o o = 1) :
    (center K o).PosSemidef := by
  refine ⟨center_isHermitian K o hK.isHermitian, fun y => ?_⟩
  let a : ℝ := (K *ᵥ y) o
  let e : T → ℝ := Pi.single o (1 : ℝ)
  let z : T → ℝ := y - a • e
  have hq : z ⬝ᵥ K *ᵥ z = y ⬝ᵥ (center K o) *ᵥ y :=
    quad_center_eq K o hK.isHermitian h1 y
  have hnonneg : 0 ≤ z ⬝ᵥ K *ᵥ z := by
    simpa using hK.2 z
  simpa [hq] using hnonneg

/-- The matrix `K - center K o` is positive semidefinite. -/
theorem sub_center_posSemidef {T : Type} [Fintype T]
    (K : Matrix T T ℝ) (o : T) (hK : K.PosSemidef) :
    (K - center K o).PosSemidef := by
  refine ⟨hK.isHermitian.sub (center_isHermitian K o hK.isHermitian), fun y => ?_⟩
  have hq : y ⬝ᵥ (K - center K o) *ᵥ y = ((K *ᵥ y) o) ^ 2 :=
    quad_sub_center K o hK.isHermitian y
  simpa [hq] using sq_nonneg ((K *ᵥ y) o)

/-- The matrix `5 • center K o + 4 • R - K` is positive semidefinite. -/
theorem variance_bound {T : Type} [Fintype T] [DecidableEq T]
    (K R : Matrix T T ℝ) (o : T)
    (hK : K.PosSemidef) (hR : R.PosSemidef) (hsub : (K - R).PosSemidef)
    (h1 : K o o = 1) (hhalf : (1 / 2 : ℝ) ≤ R o o) :
    ((5 : ℝ) • center K o + (4 : ℝ) • R - K).PosSemidef := by
  have hC_herm : (center K o).IsHermitian := center_isHermitian K o hK.isHermitian
  have hM_herm : ((5 : ℝ) • center K o + (4 : ℝ) • R - K).IsHermitian := by
    ext i j
    have hCij : center K o j i = center K o i j := by
      simpa using congrFun (congrFun hC_herm i) j
    have hRij : R j i = R i j := by
      simpa using congrFun (congrFun hR.isHermitian i) j
    have hKij : K j i = K i j := by
      simpa using congrFun (congrFun hK.isHermitian i) j
    simp [hCij, hRij, hKij]
  refine ⟨hM_herm, fun y => ?_⟩
  let a : ℝ := (K *ᵥ y) o
  let e : T → ℝ := Pi.single o (1 : ℝ)
  let z : T → ℝ := y - a • e
  have hzK : z ⬝ᵥ K *ᵥ z = y ⬝ᵥ (center K o) *ᵥ y :=
    quad_center_eq K o hK.isHermitian h1 y
  have hzR_le : z ⬝ᵥ R *ᵥ z ≤ z ⬝ᵥ K *ᵥ z := by
    have h := hsub.2 z
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at h
    linarith
  have hplus_nonneg : 0 ≤ (y + z) ⬝ᵥ R *ᵥ (y + z) := by
    simpa using hR.2 (y + z)
  have hpara :
      (y + z) ⬝ᵥ R *ᵥ (y + z) + (y - z) ⬝ᵥ R *ᵥ (y - z) =
        2 * (y ⬝ᵥ R *ᵥ y) + 2 * (z ⬝ᵥ R *ᵥ z) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, add_dotProduct, sub_dotProduct,
      dotProduct_add, dotProduct_sub]
    ring
  have hminus_eq : (y - z) ⬝ᵥ R *ᵥ (y - z) = a ^ 2 * R o o := by
    have hyz : y - z = a • e := sub_sub_cancel y (a • e)
    rw [hyz]
    simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, e,
      Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.transpose_apply]
    ring
  have hhalf_sq : a ^ 2 / 2 ≤ a ^ 2 * R o o := by
    nlinarith [sq_nonneg a, hhalf]
  have hsplit : y ⬝ᵥ K *ᵥ y - y ⬝ᵥ (center K o) *ᵥ y = a ^ 2 := by
    have h := quad_sub_center K o hK.isHermitian y
    simpa [Matrix.sub_mulVec, dotProduct_sub, a] using h
  have hquad :
      star y ⬝ᵥ ((5 : ℝ) • center K o + (4 : ℝ) • R - K) *ᵥ y =
        5 * (y ⬝ᵥ (center K o) *ᵥ y) + 4 * (y ⬝ᵥ R *ᵥ y) - y ⬝ᵥ K *ᵥ y := by
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec_assoc,
      dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [hquad]
  linarith

#print axioms center_posSemidef
#print axioms sub_center_posSemidef
#print axioms variance_bound

end MatrixVariance
