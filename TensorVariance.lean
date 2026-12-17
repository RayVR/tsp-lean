import MatrixVariance
import TensorBudget

/-!
# Tensor variance bound

This file shows a variance bound for Hadamard products of real positive semidefinite matrices.
-/

namespace TensorVariance

open Finset Matrix

noncomputable section

/-- The quadratic form of the Hadamard product of `K`. -/
def quad {T W : Type} [Fintype T] [Fintype W]
    (K : W → Matrix T T ℝ) (a : T → ℝ) : ℝ :=
  ∑ i : T, ∑ j : T, a i * a j * ∏ w : W, K w i j

/-- The quadratic form with factor `R` at index `w` and `K` at the other indices. -/
def localQuad {T W : Type} [Fintype T] [Fintype W] [DecidableEq W]
    (K : W → Matrix T T ℝ) (a : T → ℝ) (w : W) (R : Matrix T T ℝ) : ℝ :=
  ∑ i : T, ∑ j : T, a i * a j * (R i j * ∏ v ∈ univ.erase w, K v i j)

/-- A family of positive semidefinite matrices gives a nonnegative quadratic form `quad K a`. -/
theorem quad_nonneg {T W : Type} [Fintype T] [Fintype W]
    (K : W → Matrix T T ℝ) (hK : ∀ w, (K w).PosSemidef) (a : T → ℝ) :
    0 ≤ quad K a := by
  have hProd : Matrix.PosSemidef (Matrix.of fun i j : T => ∏ w : W, K w i j) :=
    TensorBudget.posSemidef_entrywiseProd Finset.univ K fun w _ => hK w
  simpa [quad] using TensorBudget.quadratic_nonneg hProd a

/-- A positive semidefinite matrix `R` and a positive semidefinite family `K` give a nonnegative
value `localQuad K a w R`. -/
theorem localQuad_nonneg {T W : Type} [Fintype T] [Fintype W] [DecidableEq W]
    (K : W → Matrix T T ℝ) (hK : ∀ v, (K v).PosSemidef)
    (a : T → ℝ) (w : W) (R : Matrix T T ℝ) (hR : R.PosSemidef) :
    0 ≤ localQuad K a w R := by
  have hProd : Matrix.PosSemidef (Matrix.of fun i j : T => ∏ v ∈ univ.erase w, K v i j) :=
    TensorBudget.posSemidef_entrywiseProd (univ.erase w) K fun v _ => hK v
  have hHad : (R.hadamard (Matrix.of fun i j : T => ∏ v ∈ univ.erase w, K v i j)).PosSemidef :=
    TensorBudget.posSemidef_hadamard hR hProd
  simpa [localQuad, hadamard_apply] using TensorBudget.quadratic_nonneg hHad a

theorem localQuad_self {T W : Type} [Fintype T] [Fintype W] [DecidableEq W]
    (K : W → Matrix T T ℝ) (a : T → ℝ) (w : W) :
    localQuad K a w (K w) = quad K a := by
  unfold localQuad quad
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_prod_erase Finset.univ (fun v => K v i j) (Finset.mem_univ w)]

/-- A sum of local matrices gives a sum of local quadratic forms. -/
theorem localQuad_sum {T W A : Type} [Fintype T] [Fintype W] [DecidableEq W]
    (K : W → Matrix T T ℝ) (a : T → ℝ) (w : W) (s : Finset A) (R : A → Matrix T T ℝ) :
    localQuad K a w (∑ x ∈ s, R x) = ∑ x ∈ s, localQuad K a w (R x) := by
  unfold localQuad
  simp only [Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := s)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem localQuad_variance_combo {T W : Type} [Fintype T] [Fintype W] [DecidableEq W]
    (K : W → Matrix T T ℝ) (a : T → ℝ) (w : W) (A B C : Matrix T T ℝ) :
    localQuad K a w ((5 : ℝ) • A + (4 : ℝ) • B - C) =
      5 * localQuad K a w A + 4 * localQuad K a w B - localQuad K a w C := by
  unfold localQuad
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The variance bound on the number of indices in `M` for a Hadamard product of positive
semidefinite matrices. -/
theorem count {T W : Type} [Fintype T] [DecidableEq T] [Fintype W] [DecidableEq W]
    (K R : W → Matrix T T ℝ) (M : Finset W) (o : T) (s : T → Finset W) (d : ℕ)
    (hK : ∀ w, (K w).PosSemidef)
    (h1 : ∀ w, K w o o = 1)
    (hs : ∀ i, (s i).card ≤ d)
    (supp : ∀ i w, w ∉ s i → ∀ j, K w i j = K w o j)
    (hR : ∀ w ∈ M,
       ((5 : ℝ) • MatrixVariance.center (K w) o + (4 : ℝ) • R w - K w).PosSemidef)
    (a : T → ℝ) :
    (M.card : ℝ) * quad K a ≤
      5 * (d : ℝ) * quad K a + 4 * ∑ w ∈ M, localQuad K a w (R w) := by
  let C : W → Matrix T T ℝ := fun w => MatrixVariance.center (K w) o
  have hC : ∀ w, (C w).PosSemidef := fun w =>
    MatrixVariance.center_posSemidef (K w) o (hK w) (h1 w)
  have hKC : ∀ w, (K w - C w).PosSemidef := fun w =>
    MatrixVariance.sub_center_posSemidef (K w) o (hK w)
  have hsuppC : ∀ i w, w ∉ s i → ∀ j, C w i j = 0 := by
    intro i w hw j
    have hij : K w i j = K w o j := supp i w hw j
    have hio : K w i o = K w o o := supp i w hw o
    simp [C, MatrixVariance.center, hij, hio, h1 w]
  have hTotal : ∑ w : W, localQuad K a w (C w) ≤ (d : ℝ) * quad K a := by
    simpa [localQuad, quad] using TensorBudget.total K C hKC hC s hs hsuppC a
  have hSubSum : ∑ w ∈ M, localQuad K a w (C w) ≤ ∑ w : W, localQuad K a w (C w) :=
    Finset.sum_le_univ_sum_of_nonneg fun w => localQuad_nonneg K hK a w (C w) (hC w)
  have hPointwise : ∀ w ∈ M,
      quad K a ≤ 5 * localQuad K a w (C w) + 4 * localQuad K a w (R w) := by
    intro w hw
    have hNonneg : 0 ≤ localQuad K a w ((5 : ℝ) • C w + (4 : ℝ) • R w - K w) :=
      localQuad_nonneg K hK a w _ (hR w hw)
    rw [localQuad_variance_combo, localQuad_self] at hNonneg
    linarith
  have hSum :
      (M.card : ℝ) * quad K a ≤
        5 * (∑ w ∈ M, localQuad K a w (C w)) + 4 * (∑ w ∈ M, localQuad K a w (R w)) := by
    calc
      (M.card : ℝ) * quad K a = ∑ _w ∈ M, quad K a := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ M, (5 * localQuad K a w (C w) + 4 * localQuad K a w (R w)) :=
        Finset.sum_le_sum hPointwise
      _ = 5 * (∑ w ∈ M, localQuad K a w (C w)) + 4 * (∑ w ∈ M, localQuad K a w (R w)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith

#print axioms quad_nonneg
#print axioms localQuad_nonneg
#print axioms count

end

end TensorVariance
