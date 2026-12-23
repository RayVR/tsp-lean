import BalanceRows

/-!
# A trace bound for two parts of a column space

The rows have signs. A subspace on the positive rows and one on the
negative rows give eigenvalues 1 and −1 of the compressed sign matrix.
Its sum of squared entries bounds the sum of their dimensions.
-/

namespace RailBridge.Paired
open Matrix Finset
open scoped Matrix
noncomputable section

variable {E J : Type} [Fintype E] [Fintype J] [DecidableEq J] {A : Matrix E J ℝ}


private theorem sq_trace_bound {S P Q : Matrix E E ℝ}
    (hs : Sᵀ = S) (hp : Pᵀ = P) (hp' : P * P = P) (hq : Qᵀ = Q) (hq' : Q * Q = Q)
    (hsp : S * P = P) (hsq : S * Q = -Q) : P.trace + Q.trace ≤ (S * S).trace := by
  have hps : P * S = P := by simpa [hs,hp] using congrArg Matrix.transpose hsp
  have hqs : Q * S = -Q := by simpa [hs,hq] using congrArg Matrix.transpose hsq
  have hzero : (P * Q).trace = 0 := by
    have he := congrArg Matrix.trace (Matrix.mul_assoc P S Q)
    rw [hps,hsq,Matrix.mul_neg,trace_neg] at he
    linarith
  have hzero' : (Q * P).trace = 0 := (trace_mul_comm _ _).trans hzero
  have ht : ∀ M : Matrix E E ℝ, 0 ≤ (Mᵀ * M).trace := by
    intro M
    simp only [trace,diag_apply,mul_apply,transpose_apply]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _
  have h := ht (S - P + Q)
  simp only [transpose_add,transpose_sub,hs,hp,hq,Matrix.add_mul,Matrix.mul_add,
    Matrix.sub_mul,Matrix.mul_sub,hps,hqs,hsp,hsq,hp',hq',trace_add,trace_sub,
    trace_neg,hzero,hzero'] at h
  linarith

variable {K : Type} [Fintype K] [DecidableEq K] {B : Matrix E K ℝ}

private theorem sub_projection (ha : 0 < (Aᵀ * A).det) (T : Matrix J K ℝ)
    (ht : A * T = B) : columnProjection A * columnProjection B = columnProjection B := by
  have hx : columnProjection A * B = B := by
    rw [← ht,← Matrix.mul_assoc,column_fix ha]
  conv_lhs => rhs; rw [columnProjection]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hx]
  rfl

private theorem fixed_sign {D : Matrix E E ℝ} (h : D * B = B) :
    D * columnProjection B = columnProjection B := by
  rw [columnProjection,← Matrix.mul_assoc,← Matrix.mul_assoc,h]

variable [DecidableEq E]

private theorem signed_trace (ha : 0 < (Aᵀ * A).det) (d : E → ℝ) :
    let L := columnProjection A
    let S := L * diagonal d * L
    (S * S).trace = ∑ i, ∑ j, d i * d j * L i j ^ 2 := by
  intro L S
  have hl : L * L = L := column_square ha
  have ht : (S * S).trace = (diagonal d * L * (diagonal d * L)).trace := by
    dsimp only [S]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (L * diagonal d) L L,hl,
      trace_mul_cycle,← Matrix.mul_assoc L,← Matrix.mul_assoc L L,hl,
      trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  rw [ht]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply,mul_apply]
  refine sum_congr rfl fun j _ => ?_
  have he : L j i = L i j := congrArg (fun M : Matrix E E ℝ => M i j) (column_symmetric A)
  rw [diagonal_mul,diagonal_mul,he]
  ring

variable {N : Type} [Fintype N] [DecidableEq N] {C : Matrix E N ℝ}

/-- The signs of the active rows bound the total dimension in the two colors. -/
theorem color_trace (ha : 0 < (Aᵀ * A).det) {d : E → ℝ}
    (hb : 0 < (Bᵀ * B).det) (hc : 0 < (Cᵀ * C).det)
    (tb : ∃ T, A * T = B) (tc : ∃ T, A * T = C)
    (hdb : diagonal d * B = B) (hdc : diagonal d * C = -C) :
    (Fintype.card K : ℝ) + Fintype.card N ≤
      ∑ i, ∑ j, d i * d j * columnProjection A i j ^ 2 := by
  let L := columnProjection A
  let D := diagonal d
  let S := L * D * L
  have hl : Lᵀ = L := column_symmetric A
  have hd : Dᵀ = D := by
    ext i j
    by_cases hij : i = j <;> simp [D,diagonal_apply,hij,Ne.symm]
  have hs : Sᵀ = S := by simp [S,hl,hd,Matrix.mul_assoc]
  obtain ⟨T,ht⟩ := tb
  obtain ⟨U,hu⟩ := tc
  have hsp : S * columnProjection B = columnProjection B := by
    dsimp only [S,L,D]
    rw [Matrix.mul_assoc,sub_projection ha T ht,Matrix.mul_assoc,fixed_sign hdb,
      sub_projection ha T ht]
  have hsq : S * columnProjection C = -columnProjection C := by
    have hh : diagonal d * columnProjection C = -columnProjection C := by
      simpa only [Matrix.neg_mul,neg_eq_iff_eq_neg] using
        fixed_sign (D := -diagonal d) (B := C) (by rw [Matrix.neg_mul,hdc,neg_neg])
    dsimp only [S,L,D]
    rw [Matrix.mul_assoc,sub_projection ha U hu,Matrix.mul_assoc,hh,
      Matrix.mul_neg,sub_projection ha U hu]
  rw [← signed_trace ha d,← trace_column hb,← trace_column hc]
  exact sq_trace_bound hs (column_symmetric B) (column_square hb)
    (column_symmetric C) (column_square hc) hsp hsq

#print axioms color_trace

omit [DecidableEq E] in
theorem projection_row_zero {i : E} (hi : ∀ k, A i k = 0) (j : E) :
    columnProjection A i j = 0 := by
  simp only [columnProjection,mul_apply,hi,zero_mul,sum_const_zero]

private theorem trace_row_estimate {u c t : ℝ} (ha : 0 < (Aᵀ * A).det)
    (hc : c ≤ 1) {i : E} (ht : columnProjection A i i ≤ t) (hu : 0 ≤ u)
    (w : E → ℝ) (hw : ∀ j, (∃ k, A i k ≠ 0) → (∃ k, A j k ≠ 0) →
      w j ≤ if i = j then u else c*u) :
    ∑ j, w j * columnProjection A i j ^ 2 ≤
      u * (c + (1-c)*t) * columnProjection A i i := by
  let L := columnProjection A
  have hsymm (j : E) : L i j = L j i :=
    congrArg (fun M : Matrix E E ℝ => M j i) (column_symmetric A)
  have he (j) : w j * L i j ^ 2 ≤
      c*u * L i j ^ 2 + if i = j then (1-c)*u * L i j ^ 2 else 0 := by
    by_cases hi : ∃ k, A i k ≠ 0
    · by_cases hj : ∃ k, A j k ≠ 0
      · apply (mul_le_mul_of_nonneg_right (hw j hi hj) (sq_nonneg _)).trans
        split <;> exact le_of_eq (by ring)
      simp only [not_exists,ne_eq,not_not] at hj
      rw [hsymm j,show L j i = 0 from projection_row_zero hj _]
      simp
    simp only [not_exists,ne_eq,not_not] at hi
    rw [show L i j = 0 from projection_row_zero hi _]
    simp
  refine (sum_le_sum fun j _ => he j).trans ?_
  rw [sum_add_distrib,← Finset.mul_sum,sum_ite_eq,if_pos (mem_univ _)]
  have hL : ∑ j, L i j ^ 2 = L i i := row_sum_square ha i
  rw [hL]
  have hpos : 0 ≤ L i i := (column_diag_bounds ha i).1
  change _ ≤ _ * L i i
  have hle : L i i ^ 2 ≤ t * L i i := by rw [sq]; exact mul_le_mul_of_nonneg_right ht hpos
  linarith only [mul_le_mul_of_nonneg_left hle (mul_nonneg (sub_nonneg.mpr hc) hu)]

variable {I : Type} [Fintype I]

/-- A bound on pair correlations suffices. Rows that vanish have no effect. -/
theorem mean_trace {c t : ℝ} (ha : 0 < (Aᵀ * A).det)
    (hc : c ≤ 1) (ht : ∀ i, columnProjection A i i ≤ t)
    {p : I → ℝ} (hp : ∀ x, 0 ≤ p x) {d : I → E → ℝ}
    (hd : ∀ x i, d x i * d x i = 1)
    (hpair : ∀ i j, i ≠ j → (∃ k, A i k ≠ 0) → (∃ k, A j k ≠ 0) →
      ∑ x, p x * (d x i * d x j) ≤ c * ∑ x, p x) :
    ∑ x, p x * (∑ i, ∑ j, d x i * d x j * columnProjection A i j ^ 2) ≤
      (∑ x, p x) * (c + (1-c)*t) * Fintype.card J := by
  rw [← trace_column ha,trace,Finset.mul_sum]
  simp only [Finset.mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  simp only [← mul_assoc,← Finset.sum_mul]
  apply trace_row_estimate ha hc (ht i) (sum_nonneg fun x _ => hp x)
  intro j hi hj
  split
  · subst j
    simp only [mul_assoc,hd,mul_one,le_refl]
  simp only [mul_assoc]
  exact hpair i j ‹_› hi hj

#print axioms mean_trace

end
end RailBridge.Paired
