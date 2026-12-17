import ShiftPositive
import FilterStep

/-!
# Count Filter

The polynomial filter combines four positive count shifts into one stronger moment bound.
-/

namespace DirectedGap

open Finset Localizing Polynomial

noncomputable section

variable {E : Type} [DecidableEq E]

/-- The value of a moment functional on one quadratic test. -/
def quad {I : Type} [Fintype I] (U : I → Finset E) (w : I → ℝ) :
    (Finset E → ℝ) →ₗ[ℝ] ℝ where
  toFun y := ∑ i, ∑ j, w i * w j * y (U i ∪ U j)
  map_add' y z := by
    simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' c y := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring

/-- The quadratic functional has its defining double sum. -/
theorem quad_apply {I : Type} [Fintype I] (U : I → Finset E) (w : I → ℝ)
    (y : Finset E → ℝ) :
    quad U w y = ∑ i, ∑ j, w i * w j * y (U i ∪ U j) := rfl

/-- Four positive count shifts imply the filtered positive moment bound. -/
theorem count_filter {r m : ℕ} (T : Finset E) (a c : ℝ) (hc : 0 ≤ c)
    (A M : Finset E → ℝ)
    (hfloor : PSD (r+m) (A + c • countOp T a M))
    (hmass : PSD (r+m) (M - countOp T a M))
    (hsq : PSD (r+m) (countOp T a (countOp T a A)))
    (hmix : PSD (r+m) (countOp T a A - countOp T a (countOp T a A))) :
    PSD r (A + (c / (2 * (m : ℝ) + 1)^2) • M) := by
  let z := countOp T a
  intro I _ U w hU
  let Q := quad U w
  let F : Polynomial ℝ →ₗ[ℝ] ℝ := {
    toFun := fun p => Q ((aeval z p) A)
    map_add' := by
      intro p q
      simp only [map_add,LinearMap.add_apply]
    map_smul' := by
      intro d p
      simp only [map_smul,LinearMap.smul_apply,RingHom.id_apply]
    }
  let G : Polynomial ℝ →ₗ[ℝ] ℝ := {
    toFun := fun p => Q ((aeval z p) M)
    map_add' := by
      intro p q
      simp only [map_add,LinearMap.add_apply]
    map_smul' := by
      intro d p
      simp only [map_smul,LinearMap.smul_apply,RingHom.id_apply]
    }
  have hF (p : Polynomial ℝ) (hp : p.natDegree ≤ m) :
      0 ≤ F (p^2) + c * G (X * p^2) := by
    have hpos := count_poly_psd T a p hp hfloor I U w hU
    have hq : 0 ≤ Q ((aeval z (p^2)) (A + c • z M)) := by
      simpa only [quad_apply] using hpos
    have hcomm : (aeval z (X * p^2)) M = (aeval z (p^2)) (z M) := by
      rw [mul_comm,map_mul,aeval_X,Module.End.mul_apply]
    change 0 ≤ Q ((aeval z (p^2)) A) + c * Q ((aeval z (X * p^2)) M)
    rw [hcomm]
    calc
      0 ≤ Q ((aeval z (p^2)) (A + c • z M)) := hq
      _ = Q ((aeval z (p^2)) A) + c * Q ((aeval z (p^2)) (z M)) := by
        rw [map_add,map_smul,Q.map_add,Q.map_smul]
        rfl
  have hG (p : Polynomial ℝ) (hp : p.natDegree ≤ m) :
      0 ≤ G ((1-X) * p^2) := by
    have hpos := count_poly_psd T a p hp hmass I U w hU
    have heq : (aeval z ((1-X) * p^2)) M =
        (aeval z (p^2)) (M - z M) := by
      rw [mul_comm,map_mul,Module.End.mul_apply,map_sub,map_one,aeval_X]
      rfl
    change 0 ≤ Q ((aeval z ((1-X) * p^2)) M)
    rw [heq]
    exact hpos
  have hSq (p : Polynomial ℝ) (hp : p.natDegree ≤ m) :
      0 ≤ F (X^2 * p^2) := by
    have hpos := count_poly_psd T a p hp hsq I U w hU
    have hpoly : X^2 * p^2 = p^2 * X^2 := by ring
    have heq : (aeval z (X^2 * p^2)) A =
        (aeval z (p^2)) (z (z A)) := by
      rw [hpoly,map_mul,Module.End.mul_apply]
      congr 1
      simp only [map_pow,pow_two,map_mul,aeval_X,Module.End.mul_apply]
    change 0 ≤ Q ((aeval z (X^2 * p^2)) A)
    rw [heq]
    exact hpos
  have hMix (p : Polynomial ℝ) (hp : p.natDegree ≤ m) :
      0 ≤ F (X * (1-X) * p^2) := by
    have hpos := count_poly_psd T a p hp hmix I U w hU
    have hpoly : X * (1-X) * p^2 = p^2 * (X * (1-X)) := by ring
    have heq : (aeval z (X * (1-X) * p^2)) A =
        (aeval z (p^2)) (z A - z (z A)) := by
      rw [hpoly,map_mul,Module.End.mul_apply,map_mul,map_sub,map_one,aeval_X,
        Module.End.mul_apply]
      congr 1
      change z (A - z A) = z A - z (z A)
      rw [map_sub]
    change 0 ≤ Q ((aeval z (X * (1-X) * p^2)) A)
    rw [heq]
    exact hpos
  have hresult := filter_step m F G c hc hF hG hSq hMix
  change 0 ≤ Q (A + (c / (2 * (m : ℝ) + 1)^2) • M)
  simpa [F,G] using hresult

#print axioms count_filter

end

end DirectedGap
