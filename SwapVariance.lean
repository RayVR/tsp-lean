import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Variance of sparse involutions

This file bounds the total variance from a family of sparse swaps.
-/

namespace SwapVariance

open Finset Matrix

noncomputable section

variable {T J : Type*} [Fintype T] [DecidableEq T]
  [Fintype J] [DecidableEq J]

private theorem moved_sq_comp (s : T ≃ T) (w : T → ℝ) :
    ∑ i ∈ univ.filter (fun i => s i ≠ i), (w (s i)) ^ 2 =
      ∑ i ∈ univ.filter (fun i => s i ≠ i), (w i) ^ 2 := by
  have h := Equiv.sum_comp s (fun i : T => if s i ≠ i then (w i) ^ 2 else 0)
  simpa [sum_filter,ne_comm] using h

private theorem one_swap_bound (s : T ≃ T) (hs : Function.Involutive s)
    (w : T → ℝ) :
    ∑ i, w i * (w i - w (s i)) ≤
      2 * ∑ i ∈ univ.filter (fun i => s i ≠ i), (w i) ^ 2 := by
  have hswap :
      (∑ i, w (s i) * (w (s i) - w (s (s i)))) =
        ∑ i, w i * (w i - w (s i)) := by
    simpa using Equiv.sum_comp s (fun i => w i * (w i - w (s i)))
  have hpair :
      2 * ∑ i, w i * (w i - w (s i)) = ∑ i, (w i - w (s i)) ^ 2 := by
    calc
      2 * ∑ i, w i * (w i - w (s i)) =
          (∑ i, w i * (w i - w (s i))) +
            ∑ i, w (s i) * (w (s i) - w (s (s i))) := by rw [hswap]; ring
      _ = ∑ i, (w i * (w i - w (s i)) +
          w (s i) * (w (s i) - w (s (s i)))) := by rw [sum_add_distrib]
      _ = ∑ i, (w i - w (s i)) ^ 2 := by
        apply sum_congr rfl
        intro i _
        rw [hs i]
        ring
  have hfilter :
      (∑ i, (w i - w (s i)) ^ 2) =
        ∑ i ∈ univ.filter (fun i => s i ≠ i), (w i - w (s i)) ^ 2 := by
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : s i = i
    · simp [hi]
    · simp [hi]
  have hsq :
      (∑ i ∈ univ.filter (fun i => s i ≠ i), (w i - w (s i)) ^ 2) ≤
        2 * ∑ i ∈ univ.filter (fun i => s i ≠ i), (w i) ^ 2 +
          2 * ∑ i ∈ univ.filter (fun i => s i ≠ i), (w (s i)) ^ 2 := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (w i + w (s i))]
  rw [moved_sq_comp s w] at hsq
  nlinarith [hpair,hfilter]

omit [DecidableEq J] in
private theorem moved_mass_bound (σ : J → T ≃ T) (K : ℕ)
    (hK : ∀ i, (univ.filter (fun j => σ j i ≠ i)).card ≤ K)
    (w : T → ℝ) :
    ∑ j, ∑ i ∈ univ.filter (fun i => σ j i ≠ i), (w i) ^ 2 ≤
      (K : ℝ) * ∑ i, (w i) ^ 2 := by
  simp_rw [sum_filter]
  rw [sum_comm]
  calc
    (∑ i : T, ∑ j : J, if σ j i ≠ i then (w i) ^ 2 else 0) =
        ∑ i : T, ((univ.filter (fun j => σ j i ≠ i)).card : ℝ) * (w i) ^ 2 := by
      apply sum_congr rfl
      intro i _
      rw [← sum_filter]
      rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i : T, (K : ℝ) * (w i) ^ 2 := by
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
        (by exact_mod_cast hK i) (sq_nonneg (w i))
    _ = (K : ℝ) * ∑ i, (w i) ^ 2 := by rw [mul_sum]

private theorem sqrt_invariant (M : Matrix T T ℝ) (hM : M.PosSemidef)
    (s : T ≃ T) (hpres : ∀ i k, M (s i) (s k) = M i k) (i k : T) :
    hM.sqrt (s i) (s k) = hM.sqrt i k := by
  let B := hM.sqrt
  let C := B.submatrix s s
  have hC : C.PosSemidef := hM.posSemidef_sqrt.submatrix s
  have hC2 : C ^ 2 = M := by
    calc
      C ^ 2 = (B ^ 2).submatrix s s := by
        simp [C,pow_two,Matrix.submatrix_mul_equiv]
      _ = M.submatrix s s := by rw [hM.sq_sqrt]
      _ = M := by
        ext a b
        exact hpres a b
  have heq : C = hM.sqrt := hC.eq_sqrt_of_sq_eq hM hC2
  exact congrFun (congrFun heq i) k

private theorem sqrt_commute (M : Matrix T T ℝ) (hM : M.PosSemidef)
    (s : T ≃ T) (hs : Function.Involutive s)
    (hpres : ∀ i k, M (s i) (s k) = M i k) (i k : T) :
    hM.sqrt (s i) k = hM.sqrt i (s k) := by
  have h := sqrt_invariant M hM s hpres (s i) k
  simpa [hs i] using h.symm

private theorem sqrt_symm (M : Matrix T T ℝ) (hM : M.PosSemidef) (i k : T) :
    hM.sqrt i k = hM.sqrt k i := by
  simpa using (hM.posSemidef_sqrt.1.apply k i)

private theorem quad_eq_root_sq (M : Matrix T T ℝ) (hM : M.PosSemidef)
    (c : T → ℝ) :
    ∑ i, ∑ k, c i * c k * M i k = ∑ i, (hM.sqrt.mulVec c i) ^ 2 := by
  let B := hM.sqrt
  let w := B.mulVec c
  have hstart :
      (∑ i, ∑ k, c i * c k * M i k) = dotProduct c (M.mulVec c) := by
    simp only [dotProduct,Matrix.mulVec]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    ring
  have hvec : c ᵥ* B = w := by
    funext i
    simp only [Matrix.vecMul,w,Matrix.mulVec]
    apply sum_congr rfl
    intro k _
    change c k * hM.sqrt k i = hM.sqrt i k * c k
    rw [sqrt_symm M hM k i]
    ring
  calc
    (∑ i, ∑ k, c i * c k * M i k) = dotProduct c (M.mulVec c) := hstart
    _ = dotProduct c ((B * B).mulVec c) := by rw [hM.sqrt_mul_self]
    _ = dotProduct c (B.mulVec w) := by rw [mulVec_mulVec]
    _ = dotProduct (c ᵥ* B) w := dotProduct_mulVec c B w
    _ = dotProduct w w := by rw [hvec]
    _ = ∑ i, (hM.sqrt.mulVec c i) ^ 2 := by simp [dotProduct,B,w,pow_two]

private theorem cross_eq_root_swap (M : Matrix T T ℝ) (hM : M.PosSemidef)
    (s : T ≃ T) (hs : Function.Involutive s)
    (hpres : ∀ i k, M (s i) (s k) = M i k) (c : T → ℝ) :
    ∑ i, ∑ k, c i * c k * M (s i) k =
      ∑ i, hM.sqrt.mulVec c (s i) * hM.sqrt.mulVec c i := by
  let B := hM.sqrt
  let w := B.mulVec c
  let cs : T → ℝ := fun i => c (s i)
  have hreindex :
      (∑ i, ∑ k, c i * c k * M (s i) k) = dotProduct cs (M.mulVec c) := by
    have hsum := Equiv.sum_comp s
      (fun i => cs i * ∑ k, M i k * c k)
    simp only [cs,hs] at hsum
    simp only [dotProduct,Matrix.mulVec,cs]
    rw [← hsum]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    rw [hs i]
    ring
  have hvec : cs ᵥ* B = fun i => w (s i) := by
    funext i
    simp only [Matrix.vecMul,cs,w,Matrix.mulVec]
    change (∑ k, c (s k) * B k i) = ∑ k, B (s i) k * c k
    have hsum := Equiv.sum_comp s (fun k => c (s k) * B k i)
    rw [← hsum]
    apply sum_congr rfl
    intro k _
    rw [hs k]
    change c k * hM.sqrt (s k) i = hM.sqrt (s i) k * c k
    rw [sqrt_commute M hM s hs hpres k i,sqrt_symm M hM k (s i)]
    ring
  calc
    (∑ i, ∑ k, c i * c k * M (s i) k) = dotProduct cs (M.mulVec c) := hreindex
    _ = dotProduct cs ((B * B).mulVec c) := by rw [hM.sqrt_mul_self]
    _ = dotProduct cs (B.mulVec w) := by rw [mulVec_mulVec]
    _ = dotProduct (cs ᵥ* B) w := dotProduct_mulVec cs B w
    _ = ∑ i, hM.sqrt.mulVec c (s i) * hM.sqrt.mulVec c i := by
      rw [hvec]
      rfl

omit [DecidableEq J] in
/-- Sparsity bounds the total swap variance for involutions that keep the matrix invariant. -/
theorem swap_variance (M : Matrix T T ℝ) (hM : M.PosSemidef)
    (σ : J → T ≃ T) (hinv : ∀ j, Function.Involutive (σ j))
    (hpres : ∀ j i k, M (σ j i) (σ j k) = M i k)
    (K : ℕ) (hK : ∀ i, (univ.filter (fun j => σ j i ≠ i)).card ≤ K)
    (c : T → ℝ) :
    ∑ j, ∑ i, ∑ k, c i * c k * (M i k - M (σ j i) k) ≤
      2 * (K : ℝ) * ∑ i, ∑ k, c i * c k * M i k := by
  let w := hM.sqrt.mulVec c
  have hinner (j : J) :
      (∑ i, ∑ k, c i * c k * (M i k - M (σ j i) k)) =
        ∑ i, w i * (w i - w (σ j i)) := by
    calc
      (∑ i, ∑ k, c i * c k * (M i k - M (σ j i) k)) =
          (∑ i, ∑ k, c i * c k * M i k) -
            ∑ i, ∑ k, c i * c k * M (σ j i) k := by
              simp_rw [mul_sub,sum_sub_distrib]
      _ = (∑ i, (w i) ^ 2) - ∑ i, w (σ j i) * w i := by
        rw [quad_eq_root_sq M hM c,
          cross_eq_root_swap M hM (σ j) (hinv j) (hpres j) c]
      _ = ∑ i, w i * (w i - w (σ j i)) := by
        rw [← sum_sub_distrib]
        apply sum_congr rfl
        intro i _
        ring
  calc
    (∑ j, ∑ i, ∑ k, c i * c k * (M i k - M (σ j i) k)) =
        ∑ j, ∑ i, w i * (w i - w (σ j i)) := by
          apply sum_congr rfl
          intro j _
          exact hinner j
    _ ≤ ∑ j, 2 * ∑ i ∈ univ.filter (fun i => σ j i ≠ i), (w i) ^ 2 :=
      sum_le_sum fun j _ => one_swap_bound (σ j) (hinv j) w
    _ = 2 * ∑ j, ∑ i ∈ univ.filter (fun i => σ j i ≠ i), (w i) ^ 2 := by
      rw [mul_sum]
    _ ≤ 2 * ((K : ℝ) * ∑ i, (w i) ^ 2) :=
      mul_le_mul_of_nonneg_left (moved_mass_bound σ K hK w) (by norm_num)
    _ = 2 * (K : ℝ) * ∑ i, ∑ k, c i * c k * M i k := by
      rw [quad_eq_root_sq M hM c]
      ring

#print axioms swap_variance

end

end SwapVariance
