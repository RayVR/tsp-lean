import CutProjector

/-!
# An upper bound on the diagonal of a projection

Suppose that k sets of rows each give full column rank.
Each row occurs in at most p sets. A positive scale for each row
can put all diagonal entries below each specified cap above p/k.
-/

namespace RailBridge.Paired
open Matrix Finset
open scoped Matrix
noncomputable section

variable {E J : Type} [Fintype E] [Fintype J] [DecidableEq J] {A : Matrix E J ℝ}

/-- A decrease of one row gives a uniform gain in the determinant ratio. -/
private theorem step_size {p k : ℕ} {t : ℝ} (ht : 0 < t) (hu : t < 1)
    (hh : (p : ℝ) < k * t) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ 0 < 1 + (s^2 - 1) * t ∧
      (1 + (s^2 - 1) * t)^k < (s^2)^p := by
  obtain ⟨u,hu',hm⟩ := exists_pos_mul_lt (sub_pos.mpr hh) ((p : ℝ) * k * t)
  let d := min u (1/2 : ℝ)
  have hd : 0 < d := lt_min hu' (by norm_num)
  have hd' : d < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hd'' : p * (k : ℝ) * t * d < k * t - (p : ℝ) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) hm
  have ha : 0 < 1 - d * t := sub_pos.mpr (mul_lt_one_of_nonneg_of_lt_one_left hd.le hd' hu.le)
  refine ⟨Real.sqrt (1 - d),Real.sqrt_pos.mpr (by linarith),?_,?_⟩
  · exact (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)).mpr (by linarith)
  rw [Real.sq_sqrt (by linarith : 0 ≤ 1 - d),show 1 + (1 - d - 1) * t = 1 - d * t by ring]
  refine ⟨ha,?_⟩
  have he : (1 - d*t)^k * (1 + k * (d*t)) ≤ 1 := by
    apply le_trans (mul_le_mul_of_nonneg_left
      (one_add_mul_le_pow (a := d*t) (by nlinarith) k)
      (pow_nonneg ha.le k))
    rw [← mul_pow]
    exact pow_le_one₀ (by exact mul_nonneg ha.le (by positivity)) (by nlinarith [sq_nonneg (d*t)])
  have hg : 1 < (1 - p*d) * (1 + k*(d*t)) := by
    nlinarith only [mul_lt_mul_of_pos_right hd'' hd]
  have hlt := lt_of_le_of_lt he hg
  have hb := lt_of_mul_lt_mul_right hlt (show 0 ≤ (1 : ℝ) + k*(d*t) by positivity)
  exact hb.trans_le (by
    simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -d) (by linarith) p)

variable [DecidableEq E] {I : Type} [Fintype I] {F : I → Finset E}

private def volume (B : Matrix E J ℝ) := (Bᵀ * B).det

private def ratio (F : I → Finset E) (B : Matrix E J ℝ) :=
  (∏ i, volume (keepRows (F i) B)) / (volume B) ^ Fintype.card I

private theorem ratio_bounds (ha : ∀ x, A *ᵥ x = 0 → x = 0)
    (hf : ∀ i x, keepRows (F i) A *ᵥ x = 0 → x = 0) :
    0 < ratio F A ∧ ratio F A ≤ 1 := by
  have hp : 0 < volume A := (gram_positive ha).det_pos
  have hr : ∀ i, 0 < volume (keepRows (F i) A) := fun i => (gram_positive (hf i)).det_pos
  constructor
  · exact div_pos (prod_pos fun i _ => hr i) (pow_pos hp _)
  rw [ratio,div_le_iff₀ (pow_pos hp _),one_mul,← card_univ,← prod_const]
  exact prod_le_prod (fun i _ => (hr i).le) (fun i _ => keep_det_le (hf i))

private theorem ratio_scale {p : ℕ} (ha : ∀ x, A *ᵥ x = 0 → x = 0)
    (hf : ∀ i x, keepRows (F i) A *ᵥ x = 0 → x = 0) {e : E}
    (he : (univ.filter fun i => e ∈ F i).card ≤ p) {s : ℝ} (hs : 0 < s) (hs1 : s < 1)
    {t : ℝ} (ht : t < columnProjection A e e) :
    (s^2)^p * ratio F A ≤ (1 + (s^2 - 1) * t)^Fintype.card I * ratio F (scaleRow e s A) := by
  have hp : 0 < volume A := (gram_positive ha).det_pos
  have hp' : 0 < volume (scaleRow e s A) := (gram_positive (scale_inj ha e hs)).det_pos
  have hle : volume (scaleRow e s A) ≤ (1 + (s^2 - 1) * t) * volume A := by
    rw [volume,scaled_det hp,mul_comm]
    apply mul_le_mul_of_nonneg_right _ hp.le
    linarith only [mul_le_mul_of_nonpos_left ht.le (show s^2 - 1 ≤ 0 by nlinarith)]
  have hh (i) : 0 < volume (keepRows (F i) A) := (gram_positive (hf i)).det_pos
  have hlo (i) : (if e ∈ F i then s^2 else 1) * volume (keepRows (F i) A) ≤
      volume (keepRows (F i) (scaleRow e s A)) := by
    rw [keep_scale]
    split
    · rw [volume,volume,scaled_det (hh i),mul_comm]
      apply mul_le_mul_of_nonneg_left _ (hh i).le
      nlinarith only [mul_nonneg (show 0 ≤ 1-s^2 by nlinarith)
        (sub_nonneg.mpr (column_diag_bounds (hh i) e).2)]
    · exact (one_mul _).le
  have hprod : (s^2)^p * (∏ i, volume (keepRows (F i) A)) ≤
      ∏ i, volume (keepRows (F i) (scaleRow e s A)) := by
    have h := prod_le_prod (s := univ) (fun i _ => mul_nonneg
      (show 0 ≤ (if e ∈ F i then s^2 else 1) by split <;> positivity) (hh i).le) (fun i _ => hlo i)
    rw [prod_mul_distrib,prod_ite,prod_const,prod_const_one,mul_one] at h
    exact le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (sq_nonneg s) (by nlinarith) he)
      (prod_nonneg fun i _ => (hh i).le)) h
  rw [ratio,ratio,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (pow_pos hp _) (pow_pos hp' _)]
  apply le_trans (mul_le_mul hprod (pow_le_pow_left₀ hp'.le hle (Fintype.card I))
    (by positivity) ((mul_nonneg (by positivity) (prod_nonneg fun i _ => (hh i).le)).trans hprod))
  rw [mul_pow]
  exact le_of_eq (by ring)

omit [DecidableEq J] in
theorem weighted_inj {u : E → ℝ} (hu : ∀ e, 0 < u e)
    (ha : ∀ x, A *ᵥ x = 0 → x = 0) : ∀ x, (diagonal u * A) *ᵥ x = 0 → x = 0 := by
  intro x hx
  apply ha
  funext e
  have he := congrFun hx e
  simpa [mulVec,dotProduct,diagonal_mul,mul_assoc,← Finset.mul_sum,(hu e).ne'] using he

/-- The row sets can overlap. The ratio of the maximum multiplicity to
the number of sets controls each diagonal entry. -/
theorem balance_columns {p : ℕ} (ha : ∀ x, A *ᵥ x = 0 → x = 0)
    (hf : ∀ i x, keepRows (F i) A *ᵥ x = 0 → x = 0)
    (hcount : ∀ e, (univ.filter fun i => e ∈ F i).card ≤ p)
    {t : ℝ} (ht : 0 < t) (hu : t < 1) (hh : (p : ℝ) < Fintype.card I * t) :
    ∃ u : E → ℝ, (∀ e, 0 < u e) ∧ ∀ e, columnProjection (diagonal u * A) e e ≤ t := by
  let B (u : E → ℝ) := diagonal u * A
  have hk (u : E → ℝ) (hp : ∀ i, 0 < u i) (i) :
      ∀ x, keepRows (F i) (B u) *ᵥ x = 0 → x = 0 := by
    have he : keepRows (F i) (B u) = diagonal u * keepRows (F i) A := by
      ext d j
      by_cases hd : d ∈ F i <;> simp [B,keepRows,diagonal_mul,hd]
    rw [he]
    exact weighted_inj hp (hf i)
  let L : Set ℝ := {z | ∃ u : E → ℝ, (∀ i, 0 < u i) ∧ ratio F (B u) = z}
  have hb : BddAbove L := by
    refine ⟨1,?_⟩
    rintro _ ⟨u,hp,rfl⟩
    exact (ratio_bounds (weighted_inj hp ha) (hk u hp)).2
  have hm : ratio F A ∈ L := by
    refine ⟨fun _ => 1,fun _ => zero_lt_one,?_⟩
    simp [B]
  have hpos : 0 < sSup L := (ratio_bounds ha hf).1.trans_le (le_csSup hb hm)
  obtain ⟨s,hs,hs1,hsp,hslt⟩ := step_size ht hu hh
  have hlt : ((1 + (s^2 - 1) * t)^Fintype.card I * sSup L) / (s^2)^p < sSup L := by
    rw [div_lt_iff₀ (by positivity),mul_comm (sSup L)]
    exact mul_lt_mul_of_pos_right hslt hpos
  obtain ⟨_,⟨u,hp,rfl⟩,hl⟩ := exists_lt_of_lt_csSup (Set.nonempty_of_mem hm) hlt
  refine ⟨u,hp,fun e => le_of_not_gt fun h => ?_⟩
  have hmem : ratio F (scaleRow e s (B u)) ∈ L := by
    refine ⟨fun j => if j = e then s*u j else u j,fun j => ?_,?_⟩
    · dsimp only
      split
      · exact mul_pos hs (hp j)
      exact hp j
    congr 1
    ext d j
    by_cases hd : d = e <;> simp [B,scaleRow,diagonal_mul,hd,mul_assoc]
  rw [div_lt_iff₀ (by positivity),mul_comm (ratio F (B u))] at hl
  exact not_le.mpr hl ((ratio_scale (weighted_inj hp ha) (hk u hp)
    (hcount e) hs hs1 h).trans
      (mul_le_mul_of_nonneg_left (le_csSup hb hmem) (pow_pos hsp _).le))

#print axioms balance_columns

end
end RailBridge.Paired
