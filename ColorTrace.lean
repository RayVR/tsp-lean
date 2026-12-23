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

private theorem sq_trace_bound_same {S P Q : Matrix E E ℝ}
    (hs : Sᵀ = S) (hp : Pᵀ = P) (hp' : P * P = P) (hq : Qᵀ = Q) (hq' : Q * Q = Q)
    (hpq : P * Q = 0) (hsp : S * P = P) (hsq : S * Q = Q) :
    P.trace + Q.trace ≤ (S * S).trace := by
  have hqp : Q * P = 0 := by simpa [hp, hq] using congrArg Matrix.transpose hpq
  have h := sq_trace_bound (P := P + Q) (Q := 0) hs (by simp [hp,hq])
    (by simp [Matrix.add_mul,Matrix.mul_add,hp',hq',hpq,hqp]) (by simp) (by simp)
    (by rw [Matrix.mul_add,hsp,hsq]) (by simp)
  simpa using h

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

omit [DecidableEq E] in
private theorem frobenius_trace (M : Matrix E E ℝ) :
    (Mᵀ * M).trace = ∑ i, ∑ j, M i j ^ 2 := by
  simp only [trace, diag_apply, mul_apply, transpose_apply, sq]
  rw [sum_comm]

private theorem commutator_trace (ha : 0 < (Aᵀ * A).det) (d : E → ℝ)
    (hd : ∀ e, d e ^ 2 = 1) :
    let L := columnProjection A
    let D := diagonal d
    let K := L * D * L
    let R : Matrix E E ℝ := L + L - 1
    (1 / 32 : ℝ) *
        (∑ i, ∑ j, (∑ k, R i k * R k j * d k * (d j - d i)) ^ 2) =
      (K * K).trace - ((K * K) * (K * K)).trace := by
  intro L D K R
  have hl : L * L = L := column_square ha
  have hlt : Lᵀ = L := column_symmetric A
  have hdt : Dᵀ = D := by
    ext i j
    by_cases hij : i = j <;> simp [D, diagonal_apply, hij, Ne.symm]
  have hd2 : D * D = 1 := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [D, diagonal_apply, ← sq, hd]
    · simp [D, diagonal_apply, hij]
  let X := R * D * R * D - D * R * D * R
  let Y := L * D * L * D - D * L * D * L
  have hx : X = (4 : ℝ) • Y := by
    dsimp only [X, Y, R]
    calc
      (L + L - 1) * D * (L + L - 1) * D -
          D * (L + L - 1) * D * (L + L - 1) =
        (4 : ℝ) • (L * D * L * D - D * L * D * L) +
          (2 : ℝ) • (D * D * L - L * (D * D)) := by
            noncomm_ring
            module
      _ = (4 : ℝ) • (L * D * L * D - D * L * D * L) := by rw [hd2]; simp
  have hxe (i j) : X i j = ∑ k, R i k * R k j * d k * (d j - d i) := by
    have hrd (a b) : (R * D) a b = R a b * d b := by simp [D]
    have hdr (a b) : (D * R) a b = d a * R a b := by simp [D]
    dsimp only [X]
    rw [show R * D * R * D = (R * D) * (R * D) by noncomm_ring]
    rw [show D * R * D * R = (D * R) * (D * R) by noncomm_ring]
    rw [sub_apply, mul_apply, mul_apply]
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    rw [hrd, hrd, hdr, hdr]
    ring
  have hyt : Yᵀ = -Y := by
    dsimp only [Y]
    simp only [transpose_sub, transpose_mul, hlt, hdt]
    noncomm_ring
  simp_rw [← hxe]
  rw [← frobenius_trace X]
  have hscale : ((((4 : ℝ) • Y)ᵀ * ((4 : ℝ) • Y)).trace) =
      16 * (Yᵀ * Y).trace := by
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul]
    simp only [smul_eq_mul]
    ring
  rw [hx, hscale]
  have hyprod : (Yᵀ * Y).trace = -(Y * Y).trace := by
    rw [hyt, Matrix.neg_mul, trace_neg]
  rw [hyprod]
  have htrace :
      (Y * Y).trace = 2 * ((K * K) * (K * K)).trace - 2 * (K * K).trace := by
    let U := L * D * L * D
    let V := D * L * D * L
    have hy : Y = U - V := rfl
    have hut : Uᵀ = V := by
      dsimp only [U, V]
      simp only [transpose_mul, hlt, hdt]
      noncomm_ring
    have hvt : Vᵀ = U := by
      rw [← hut, transpose_transpose]
    have hlu : L * U = U := by
      calc
        L * U = (L * L) * D * L * D := by dsimp only [U]; noncomm_ring
        _ = U := by rw [hl]
    have hkv : K * K = U * L := by
      calc
        K * K = L * D * (L * L) * D * L := by dsimp only [K]; noncomm_ring
        _ = U * L := by rw [hl]
    have huv : U * V = K * K := by
      calc
        U * V = L * D * L * (D * D) * L * D * L := by
          dsimp only [U, V]
          noncomm_ring
        _ = L * D * L * L * D * L := by rw [hd2]; simp
        _ = K * K := by dsimp only [K]; noncomm_ring
    have hkv4 : ((K * K) * (K * K)).trace = (U * U).trace := by
      rw [hkv]
      calc
        ((U * L) * (U * L)).trace = ((U * U) * L).trace := by
          congr 1
          calc
            (U * L) * (U * L) = U * (L * U) * L := by noncomm_ring
            _ = (U * U) * L := by rw [hlu]
        _ = (L * (U * U)).trace := trace_mul_comm (U * U) L
        _ = (U * U).trace := by rw [← Matrix.mul_assoc, hlu]
    have hvv : (V * V).trace = (U * U).trace := by
      rw [← trace_transpose, transpose_mul, hvt]
    have hvu : (V * U).trace = (K * K).trace := by
      rw [trace_mul_comm, huv]
    have hyy : Y * Y = U * U - U * V - V * U + V * V := by rw [hy]; noncomm_ring
    rw [hyy, trace_add, trace_sub, trace_sub, huv, hvu, hvv, ← hkv4]
    ring
  rw [htrace]
  ring

variable {N : Type} [Fintype N] [DecidableEq N] {C : Matrix E N ℝ}

/-- The sign of each active row bounds the total dimension in both colors. -/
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

/-- The reflection commutator strengthens the dimension bound. -/
theorem color_commutator (ha : 0 < (Aᵀ * A).det) {d : E → ℝ}
    (hb : 0 < (Bᵀ * B).det) (hc : 0 < (Cᵀ * C).det)
    (tb : ∃ T, A * T = B) (tc : ∃ T, A * T = C)
    (hdb : diagonal d * B = B) (hdc : diagonal d * C = -C)
    (hd : ∀ e, d e ^ 2 = 1) :
    let R : Matrix E E ℝ := columnProjection A + columnProjection A - 1
    (Fintype.card K : ℝ) + Fintype.card N +
        (1 / 32 : ℝ) *
          (∑ i, ∑ j, (∑ k, R i k * R k j * d k * (d j - d i)) ^ 2) ≤
      ∑ i, ∑ j, d i * d j * columnProjection A i j ^ 2 := by
  intro R
  let L := columnProjection A
  let D := diagonal d
  let S := L * D * L
  let P := columnProjection B
  let Q := columnProjection C
  have hlt : Lᵀ = L := column_symmetric A
  have hdt : Dᵀ = D := by
    ext i j
    by_cases hij : i = j <;> simp [D, diagonal_apply, hij, Ne.symm]
  have hst : Sᵀ = S := by simp [S, hlt, hdt, Matrix.mul_assoc]
  obtain ⟨T, ht⟩ := tb
  obtain ⟨U, hu⟩ := tc
  have hsp : S * P = P := by
    dsimp only [S, L, D, P]
    rw [Matrix.mul_assoc, sub_projection ha T ht, Matrix.mul_assoc, fixed_sign hdb,
      sub_projection ha T ht]
  have hsq : S * Q = -Q := by
    have hh : diagonal d * columnProjection C = -columnProjection C := by
      simpa only [Matrix.neg_mul, neg_eq_iff_eq_neg] using
        fixed_sign (D := -diagonal d) (B := C) (by rw [Matrix.neg_mul, hdc, neg_neg])
    dsimp only [S, L, D, Q]
    rw [Matrix.mul_assoc, sub_projection ha U hu, Matrix.mul_assoc, hh,
      Matrix.mul_neg, sub_projection ha U hu]
  have hps : P * S = P := by
    have hpt : Pᵀ = P := column_symmetric B
    simpa only [transpose_mul, hst, hpt] using congrArg Matrix.transpose hsp
  have hpq_neg : P * Q = -(P * Q) := by
    calc
      P * Q = (P * S) * Q := by rw [hps]
      _ = P * (S * Q) := Matrix.mul_assoc P S Q
      _ = P * (-Q) := by rw [hsq]
      _ = -(P * Q) := Matrix.mul_neg P Q
  have hpq : P * Q = 0 := by
    ext i j
    simp only [zero_apply]
    have he := congrArg (fun M : Matrix E E ℝ => M i j) hpq_neg
    simp only [neg_apply] at he
    linarith
  have hs2p : (S * S) * P = P := by rw [Matrix.mul_assoc, hsp, hsp]
  have hs2q : (S * S) * Q = Q := by
    rw [Matrix.mul_assoc, hsq, Matrix.mul_neg, hsq, neg_neg]
  have hbound : P.trace + Q.trace ≤ ((S * S) * (S * S)).trace :=
    sq_trace_bound_same (by simp [hst]) (column_symmetric B) (column_square hb)
      (column_symmetric C) (column_square hc) hpq hs2p hs2q
  have hid :
      (1 / 32 : ℝ) *
          (∑ i, ∑ j, (∑ k, R i k * R k j * d k * (d j - d i)) ^ 2) =
        (S * S).trace - ((S * S) * (S * S)).trace := by
    simpa only [L, D, S, R] using commutator_trace ha d hd
  have hsigned : (S * S).trace =
      ∑ i, ∑ j, d i * d j * columnProjection A i j ^ 2 := by
    simpa only [L, D, S] using signed_trace ha d
  rw [← trace_column hb, ← trace_column hc]
  change P.trace + Q.trace + _ ≤ _
  rw [hid, ← hsigned]
  linarith

#print axioms color_commutator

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
