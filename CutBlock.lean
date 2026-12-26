import CutSpectrum
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Four-edge blocks of a reflection

The block has a fixed vector because the cut cannot be empty.
The other three eigenvectors account for every exterior column.
The determinant calculation also covers a singular cut block.
-/

namespace CutLaw

open Finset Matrix

variable {A U : Matrix (Fin 4) (Fin 4) ℝ}

private theorem det_rotate (hU : Uᵀ * U = 1) (M : Matrix (Fin 4) (Fin 4) ℝ) :
    (Uᵀ * M * U).det = M.det := by
  rw [det_mul, det_mul, mul_right_comm, ← det_mul, hU, det_one, one_mul]

private theorem diagonalize (hA : A.IsHermitian) (hfix : (1 - A).det = 0) :
    ∃ (U : Matrix (Fin 4) (Fin 4) ℝ) (d : Fin 4 → ℝ),
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ Uᵀ * A * U = diagonal d ∧ d 0 = 1 := by
  let V : Matrix (Fin 4) (Fin 4) ℝ := hA.eigenvectorUnitary
  have hV : Vᵀ * V = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hv : V * Vᵀ = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hd : Vᵀ * A * V = diagonal hA.eigenvalues := by
    simpa [V, Matrix.star_eq_conjTranspose] using hA.star_mul_self_mul_eq_diagonal
  have hm := (det_rotate hV (1 - A)).trans hfix
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,hV,hd,← diagonal_one,diagonal_sub,
    det_diagonal, prod_eq_zero_iff] at hm
  obtain ⟨i,_,hi⟩ := hm
  let σ := Equiv.swap 0 i
  refine ⟨V.submatrix id σ, hA.eigenvalues ∘ σ,?_,?_,?_,?_⟩
  · rw [transpose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
      hV,submatrix_one _ σ.injective]
  · rw [transpose_submatrix, submatrix_mul_equiv,hv,submatrix_id_id]
  · rw [transpose_submatrix]
    change Vᵀ.submatrix σ id * A.submatrix id id * V.submatrix id σ = _
    rw [← submatrix_mul _ _ _ _ _ Function.bijective_id,
      ← submatrix_mul _ _ _ _ _ Function.bijective_id, hd, submatrix_diagonal _ _ σ.injective]
  · change 1 - hA.eigenvalues i = 0 at hi
    simpa [σ] using (sub_eq_zero.mp hi).symm

variable {E : Type} [Fintype E] {B : Matrix (Fin 4) E ℝ} {d : Fin 4 → ℝ}

omit [Fintype E] in
private theorem column_rotate (e : E) :
    Uᵀ * vecMulVec (Bᵀ e) (Bᵀ e) * U =
      vecMulVec ((Uᵀ * B)ᵀ e) ((Uᵀ * B)ᵀ e) := by
  ext i j
  simp only [Matrix.mul_apply,transpose_apply,vecMulVec_apply,sum_mul,mul_sum]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  ring

private theorem square_columns (hU : Uᵀ * U = 1) (hu : U * Uᵀ = 1)
    (hd : Uᵀ * A * U = diagonal d) (hB : B * Bᵀ = 1 - A * A) (i : Fin 4) :
    (∑ e, (Uᵀ * B) i e ^ 2) = 1 - d i ^ 2 := by
  have hp : (Uᵀ * B) * (Uᵀ * B)ᵀ = 1 - diagonal d * diagonal d := by
    rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,← Matrix.mul_assoc B,hB,
      ← Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hU,← hd]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U Uᵀ, hu, Matrix.one_mul]
  rw [diagonal_mul_diagonal] at hp
  have he := congrArg (fun M => M i i) hp
  simpa only [Matrix.sub_apply, Matrix.one_apply_eq, diagonal_mul, diagonal_apply_eq,
    Matrix.mul_apply, transpose_apply, sq] using he

private theorem interior_weight (hU : Uᵀ * U = 1) (hu : U * Uᵀ = 1)
    (hd : Uᵀ * A * U = diagonal d) (h₀ : d 0 = 1)
    (hA : ∀ i, A i i = 0) (hs : ∀ i, 0 ≤ 1-d i^2)
    {s : ℝ} (hn : 0 ≤ coeff s (d 2) (d 3) ∧ 0 ≤ coeff s (d 1) (d 3) ∧
      0 ≤ coeff s (d 1) (d 2)) (j : Fin 4) :
    let b := (1 : Matrix (Fin 4) (Fin 4) ℝ)ᵀ j
    s*(1+d 1)*(1+d 2)*(1+d 3)/4 ≤ A.det - (A - vecMulVec b b).det := by
  intro b
  have he : U * diagonal d * Uᵀ = A := by
    rw [← hd,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul,Matrix.mul_assoc,hu,
      Matrix.mul_one]
  have hz := congrArg (fun M => M j j) he
  change (U * diagonal d * Uᵀ) j j = A j j at hz
  rw [Matrix.mul_apply,hA,Fin.sum_univ_four] at hz
  simp only [Matrix.mul_diagonal,transpose_apply,h₀] at hz
  have hc := congrArg (fun M => M j j) hu
  change (U * Uᵀ) j j = (1 : Matrix (Fin 4) (Fin 4) ℝ) j j at hc
  rw [Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply_eq] at hc
  simp only [transpose_apply] at hc
  dsimp only [b]
  rw [← det_rotate hU A, ← det_rotate hU (A - _), Matrix.mul_sub,
    Matrix.sub_mul,hd,column_rotate,Matrix.mul_one,transpose_transpose,det_drop,h₀]
  simp only [one_mul]
  apply interior_drop hn.2.2 hn.2.1 hn.1 (hs 1) (hs 2) (hs 3)
  · linarith only [hz]
  linarith only [hc]

omit [Fintype E] in
private theorem exterior_weight (hU : Uᵀ * U = 1)
    (hd : Uᵀ * A * U = diagonal d) (h₀ : d 0 = 1)
    (e : E) (hz : (Uᵀ * B) 0 e = 0) (s : ℝ) :
    let x := (Uᵀ * B)ᵀ e
    let W := vecMulVec (Bᵀ e) (Bᵀ e)
    A.det - (A - W).det - s * ((A+1).det - (A+1 - W).det) / 8 =
      x 1 ^ 2 * coeff s (d 2) (d 3) + x 2 ^ 2 * coeff s (d 1) (d 3) +
        x 3 ^ 2 * coeff s (d 1) (d 2) := by
  intro x W
  have ht : Uᵀ * (A + 1) * U = diagonal (fun i => d i + 1) := by
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,hd,hU,← diagonal_one,diagonal_add]
  dsimp only [W,x]
  rw [← det_rotate hU A,← det_rotate hU (A - _),← det_rotate hU (A+1),
    ← det_rotate hU (A+1-_)]
  simp only [Matrix.mul_sub,Matrix.sub_mul,hd,ht,column_rotate,det_drop,transpose_apply,hz,h₀,coeff]
  ring

/-- The first event is odd crossing. The second is inclusion of the whole
cut. One coefficient works for all subsets of the edge set. -/
theorem spectrum_of_block {q u : ℝ} {v w : E → ℝ}
    (hA : A.IsHermitian) (ht : ∀ j, A j j = 0) (hfix : (1 - A).det = 0)
    (hB : B * Bᵀ = 1 - A * A) (hq : q = (1 - A.det)/2) (hu : u = (A + 1).det/16)
    (hv : ∀ e, (4*v e ≤ 0 ∧ w e = u/2 ∧ ∃ j : Fin 4,
        let b := (1 : Matrix (Fin 4) (Fin 4) ℝ)ᵀ j
        4*v e = (A - vecMulVec b b).det - A.det) ∨
      (let W := vecMulVec (Bᵀ e) (Bᵀ e)
       4*v e = A.det - (A - W).det ∧
       32*w e = (A + 1 - W).det - (A + 1).det)) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ ∀ S : Finset E,
      (∑ e ∈ S, (v e + s * w e)) ≤ (51/80 - (q + s*u))/2 := by
  obtain ⟨V,t,hV,hV',hd,h₀⟩ := diagonalize hA hfix
  have hs := square_columns hV hV' hd hB
  have hnn (i : Fin 4) : 0 ≤ 1 - t i ^ 2 := by
    rw [← hs]
    exact sum_nonneg fun e _ => sq_nonneg _
  have he (i : Fin 4) : -1 ≤ t i := by nlinarith only [hnn i,sq_nonneg (t i + 1)]
  have ht' : (diagonal t).trace = 0 := by
    rw [← hd,trace_mul_cycle,hV',Matrix.one_mul]
    simp [Matrix.trace,Matrix.diag,ht]
  rw [trace_diagonal,Fin.sum_univ_four,h₀] at ht'
  obtain ⟨s,h₁,h₂,hn,hnum⟩ := pick_bonus (he 1) (he 2) (he 3) (by linarith)
  have hq' : q = (1 - t 1 * t 2 * t 3)/2 := by
    rw [hq,← det_rotate hV A,hd,det_diagonal,Fin.prod_univ_four,h₀,one_mul]
  have hu' : u = (1+t 1)*(1+t 2)*(1+t 3)/8 := by
    rw [hu,← det_rotate hV (A+1),Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,hd,hV,
      ← diagonal_one,diagonal_add,det_diagonal,Fin.prod_univ_four,h₀]
    ring
  let X := Vᵀ * B
  have hzero : ∑ e, X 0 e ^ 2 = 0 := by dsimp [X]; rw [hs,h₀]; norm_num
  have hz (e : E) : X 0 e = 0 := by
    exact sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg (fun e _ => sq_nonneg (X 0 e))).mp hzero e (mem_univ e))
  have hcol (e : E) : 4*(v e + s*w e) ≤
      X 1 e ^ 2 * max (coeff s (t 2) (t 3)) 0 + X 2 e ^ 2 * max (coeff s (t 1) (t 3)) 0 +
      X 3 e ^ 2 * max (coeff s (t 1) (t 2)) 0 := by
    rcases hv e with ⟨hv₀,hw,j,hj⟩|⟨hv₁,hw⟩
    · refine le_trans (b := (0:ℝ)) ?_ (by positivity)
      rcases hn with rfl|hn
      · simpa using hv₀
      dsimp only at hj
      rw [hw,hu']
      linarith only [hj,interior_weight hV hV' hd h₀ ht hnn hn j]
    have hx := exterior_weight hV hd h₀ e (B := B) (hz e) s
    dsimp only [transpose_apply] at hx
    have hval : 4*(v e + s*w e) =
        X 1 e ^ 2 * coeff s (t 2) (t 3) + X 2 e ^ 2 * coeff s (t 1) (t 3) +
        X 3 e ^ 2 * coeff s (t 1) (t 2) := by
      unfold X
      linarith only [hx,hv₁,congrArg (fun z : ℝ => s*z) hw]
    rw [hval]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _)))
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _))
  refine ⟨s,h₁,h₂,fun S => ?_⟩
  have hh := column_budget (fun e => X 1 e ^ 2) (fun e => X 2 e ^ 2) (fun e => X 3 e ^ 2)
    (fun e => v e + s*w e) _ _ _ hcol (fun e => sq_nonneg _) (fun e => sq_nonneg _)
    (fun e => sq_nonneg _) S
  unfold X at hh
  rw [hs,hs,hs] at hh
  rw [hq',hu']
  linarith only [hh.trans hnum]

#print axioms spectrum_of_block

end CutLaw
