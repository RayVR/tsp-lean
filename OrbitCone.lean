import BoxOrbit
import OrbitMinimax

open scoped BigOperators Matrix

namespace OrbitCone

section Minimax

variable {m n k : Type*}

private lemma reweight_sub [Fintype m]
    (A : Matrix m n ℝ) (c : n → ℝ) (v : n → ℝ) (y : m → ℝ) :
    EqualityOrbit.reweight A (c - v) y = EqualityOrbit.reweight A c y - v := by
  unfold EqualityOrbit.reweight
  abel

private lemma dotProduct_mulVec_eq_dotProduct_transpose [Fintype n] [Fintype k]
    (D : Matrix n k ℝ) (w : k → ℝ) (z : n → ℝ) :
    (D *ᵥ w) ⬝ᵥ z = w ⬝ᵥ (Dᵀ *ᵥ z) := by
  simpa [Matrix.transpose_transpose] using EqualityOrbit.dotProduct_transpose_mulVec Dᵀ w z

private lemma weak_duality_gap [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (c : n → ℝ) (D : Matrix n k ℝ)
    (y : m → ℝ) (w : k → ℝ) (z : n → ℝ)
    (hz_ker : A *ᵥ z = 0) (hz_l1 : ∑ i, |z i| ≤ 1) :
    c ⬝ᵥ z - w ⬝ᵥ (Dᵀ *ᵥ z) ≤ ‖EqualityOrbit.reweight A c y - D *ᵥ w‖ := by
  have hweak := OrbitMinimax.weak_duality A (c - D *ᵥ w) y z hz_ker hz_l1
  rw [reweight_sub, sub_dotProduct, dotProduct_mulVec_eq_dotProduct_transpose] at hweak
  exact hweak

/-- Each feasible dual vector gives a lower bound on the sup norm of `EqualityOrbit.reweight A c y - D *ᵥ w`. -/
theorem weak_duality [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (c : n → ℝ) (D : Matrix n k ℝ)
    (y : m → ℝ) (w : k → ℝ) (z : n → ℝ)
    (hw : ∀ j, 0 ≤ w j)
    (hz_ker : A *ᵥ z = 0)
    (hz_cone : ∀ j, (Dᵀ *ᵥ z) j ≤ 0)
    (hz_l1 : ∑ i, |z i| ≤ 1) :
    c ⬝ᵥ z ≤ ‖EqualityOrbit.reweight A c y - D *ᵥ w‖ := by
  have hgap := weak_duality_gap A c D y w z hz_ker hz_l1
  have hdot_nonpos : w ⬝ᵥ (Dᵀ *ᵥ z) ≤ 0 :=
    Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hw j) (hz_cone j)
  linarith only [hgap, hdot_nonpos]

/-- When primal and dual values are equal, each positive generator weight gives a zero coordinate in `Dᵀ *ᵥ z`. -/
theorem complementary_slackness [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (c : n → ℝ) (D : Matrix n k ℝ)
    (y : m → ℝ) (w : k → ℝ) (z : n → ℝ)
    (hw : ∀ j, 0 ≤ w j)
    (hz_ker : A *ᵥ z = 0)
    (hz_cone : ∀ j, (Dᵀ *ᵥ z) j ≤ 0)
    (hz_l1 : ∑ i, |z i| ≤ 1)
    (heq : ‖EqualityOrbit.reweight A c y - D *ᵥ w‖ = c ⬝ᵥ z) :
    ∀ j, 0 < w j → (Dᵀ *ᵥ z) j = 0 := by
  have hgap := weak_duality_gap A c D y w z hz_ker hz_l1
  have hdot_nonpos : w ⬝ᵥ (Dᵀ *ᵥ z) ≤ 0 :=
    Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hw j) (hz_cone j)
  have hdot_zero : w ⬝ᵥ (Dᵀ *ᵥ z) = 0 := by linarith only [hgap, hdot_nonpos, heq]
  have hneg_zero : ∑ j : k, -(w j * (Dᵀ *ᵥ z) j) = 0 := by
    rw [Finset.sum_neg_distrib]
    exact neg_eq_zero.mpr hdot_zero
  have hall_zero : ∀ j ∈ (Finset.univ : Finset k), -(w j * (Dᵀ *ᵥ z) j) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hw j) (hz_cone j))).mp hneg_zero
  intro j hwj
  have hmul : w j * (Dᵀ *ᵥ z) j = 0 := neg_eq_zero.mp (hall_zero j (Finset.mem_univ j))
  exact (mul_eq_zero.mp hmul).resolve_left hwj.ne'

private def coneScale [Fintype n] [Fintype k] (D : Matrix n k ℝ) : ℝ :=
  1 + ∑ i : n, ∑ j : k, |D i j|

private lemma coneScale_pos [Fintype n] [Fintype k] (D : Matrix n k ℝ) :
    0 < coneScale D := by
  unfold coneScale
  have hnn : 0 ≤ ∑ i : n, ∑ j : k, |D i j| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  linarith only [hnn]

private lemma abs_transpose_mulVec_lt_coneScale [Fintype n] [Fintype k]
    (D : Matrix n k ℝ) (p q : n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hsum : ∑ i, (p i + q i) ≤ 1) (j : k) :
    |(Dᵀ *ᵥ (p - q)) j| < coneScale D := by
  have h1 : |(Dᵀ *ᵥ (p - q)) j| ≤ ∑ i : n, |D i j| := by
    calc
      |(Dᵀ *ᵥ (p - q)) j| = |∑ i : n, D i j * (p i - q i)| := rfl
      _ ≤ ∑ i : n, |D i j * (p i - q i)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : n, |D i j| * |p i - q i| := by
          refine Finset.sum_congr rfl fun i _ => abs_mul _ _
      _ ≤ ∑ i : n, |D i j| * 1 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hpiq : p i + q i ≤ 1 :=
            (Finset.single_le_sum (fun i' _ => add_nonneg (hp i') (hq i'))
              (Finset.mem_univ i)).trans hsum
          have habs : |p i - q i| ≤ 1 := by
            rw [abs_le]
            constructor <;> linarith only [hp i, hq i, hpiq]
          exact mul_le_mul_of_nonneg_left habs (abs_nonneg _)
      _ = ∑ i : n, |D i j| := by simp
  have h2 : ∑ i : n, |D i j| ≤ ∑ i : n, ∑ j' : k, |D i j'| := by
    refine Finset.sum_le_sum fun i _ => ?_
    exact Finset.single_le_sum (fun j' _ => abs_nonneg (D i j')) (Finset.mem_univ j)
  unfold coneScale
  linarith only [h1, h2]

private def auxA [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) (D : Matrix n k ℝ) :
    Matrix ((m ⊕ Unit) ⊕ k) ((n ⊕ n) ⊕ (Unit ⊕ k)) ℝ
  | Sum.inl (Sum.inl a), Sum.inl (Sum.inl i) => -A a i
  | Sum.inl (Sum.inl a), Sum.inl (Sum.inr i) => A a i
  | Sum.inl (Sum.inl _), Sum.inr _ => 0
  | Sum.inl (Sum.inr ()), Sum.inl (Sum.inl _) => 1
  | Sum.inl (Sum.inr ()), Sum.inl (Sum.inr _) => 1
  | Sum.inl (Sum.inr ()), Sum.inr (Sum.inl ()) => 1
  | Sum.inl (Sum.inr ()), Sum.inr (Sum.inr _) => 0
  | Sum.inr j, Sum.inl (Sum.inl i) => D i j
  | Sum.inr j, Sum.inl (Sum.inr i) => -D i j
  | Sum.inr _, Sum.inr (Sum.inl ()) => 0
  | Sum.inr j, Sum.inr (Sum.inr j') => if j' = j then coneScale D else 0

private def auxB : (m ⊕ Unit) ⊕ k → ℝ
  | Sum.inl (Sum.inl _) => 0
  | Sum.inl (Sum.inr ()) => 1
  | Sum.inr _ => 0

private def auxC (c : n → ℝ) : (n ⊕ n) ⊕ (Unit ⊕ k) → ℝ
  | Sum.inl (Sum.inl i) => -c i
  | Sum.inl (Sum.inr i) => c i
  | Sum.inr _ => 0

private lemma boxFeasible_aux_nonempty [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℝ) (D : Matrix n k ℝ) :
    (BoxOrbit.boxFeasible (auxA A D) (auxB (m := m) (k := k))).Nonempty := by
  let x₀ : (n ⊕ n) ⊕ (Unit ⊕ k) → ℝ
    | Sum.inr (Sum.inl ()) => 1
    | _ => 0
  refine ⟨x₀, ?_, ?_⟩
  · ext r
    rcases r with (a | ⟨⟩) | j <;>
      simp [auxA, auxB, x₀, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  · intro col
    rcases col with (i | i) | (⟨⟩ | j) <;> simp [x₀]

/-- Each cone orbit problem has a primal witness `(y, w)` and a dual witness `z` with equal values. -/
theorem exists_minimax_witnesses [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (c : n → ℝ) (D : Matrix n k ℝ) :
    ∃ (y : m → ℝ) (w : k → ℝ) (z : n → ℝ),
      (∀ j, 0 ≤ w j) ∧
      A *ᵥ z = 0 ∧
      (∀ j, (Dᵀ *ᵥ z) j ≤ 0) ∧
      (∑ i, |z i| ≤ 1) ∧
      ‖EqualityOrbit.reweight A c y - D *ᵥ w‖ = c ⬝ᵥ z := by
  classical
  let M : ℝ := coneScale D
  have hM_pos : 0 < M := coneScale_pos D
  obtain ⟨x, yAux, hx_opt, hdual_eq, _⟩ :=
    BoxOrbit.exists_dualBound_eq_min (auxA A D) (auxB (m := m) (k := k)) (auxC (k := k) c)
      (boxFeasible_aux_nonempty A D)
  let p : n → ℝ := fun i => x (Sum.inl (Sum.inl i))
  let q : n → ℝ := fun i => x (Sum.inl (Sum.inr i))
  let s : ℝ := x (Sum.inr (Sum.inl ()))
  let u : k → ℝ := fun j => x (Sum.inr (Sum.inr j))
  let z : n → ℝ := p - q
  let y : m → ℝ := fun a => yAux (Sum.inl (Sum.inl a))
  let t : ℝ := yAux (Sum.inl (Sum.inr ()))
  let w : k → ℝ := fun j => yAux (Sum.inr j)
  let r : n → ℝ := EqualityOrbit.reweight A c y - D *ᵥ w
  have hp_nn : ∀ i, 0 ≤ p i := fun i => (hx_opt.1.2 (Sum.inl (Sum.inl i))).1
  have hq_nn : ∀ i, 0 ≤ q i := fun i => (hx_opt.1.2 (Sum.inl (Sum.inr i))).1
  have hs_nn : 0 ≤ s := (hx_opt.1.2 (Sum.inr (Sum.inl ()))).1
  have hu_nn : ∀ j, 0 ≤ u j := fun j => (hx_opt.1.2 (Sum.inr (Sum.inr j))).1
  have hz_ker : A *ᵥ z = 0 := by
    ext a
    have hrow := congrFun hx_opt.1.1 (Sum.inl (Sum.inl a))
    simp only [auxA, auxB, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, zero_mul,
      Finset.sum_const_zero, add_zero, neg_mul] at hrow
    change ∑ i : n, A a i * (p i - q i) = 0
    have hrew : (∑ i : n, A a i * (p i - q i)) =
        (∑ i : n, A a i * p i) - ∑ i : n, A a i * q i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hneg : (∑ i : n, -(A a i * p i)) = -(∑ i : n, A a i * p i) :=
      Finset.sum_neg_distrib
    rw [hrew]
    dsimp only [p, q]
    linarith only [hrow, hneg]
  have hsum_pq : ∑ i : n, (p i + q i) ≤ 1 := by
    have hrow := congrFun hx_opt.1.1 (Sum.inl (Sum.inr ()))
    simp only [auxA, auxB, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, one_mul, zero_mul,
      Finset.sum_const_zero, add_zero, Fintype.sum_unique] at hrow
    rw [Finset.sum_add_distrib]
    dsimp only [p, q, s] at hs_nn ⊢
    linarith only [hrow, hs_nn]
  have hz_l1 : ∑ i : n, |z i| ≤ 1 := by
    calc
      ∑ i : n, |z i| = ∑ i : n, |p i - q i| := rfl
      _ ≤ ∑ i : n, (p i + q i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_le]
          constructor <;> linarith only [hp_nn i, hq_nn i]
      _ ≤ 1 := hsum_pq
  have hrow_cone : ∀ j : k, (Dᵀ *ᵥ z) j + M * u j = 0 := by
    intro j
    have hrow := congrFun hx_opt.1.1 (Sum.inr j)
    simp only [auxA, auxB, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, zero_mul, zero_add,
      Fintype.sum_unique, neg_mul, ite_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hrow
    change (∑ i : n, D i j * (p i - q i)) + M * u j = 0
    have hrew : (∑ i : n, D i j * (p i - q i)) =
        (∑ i : n, D i j * p i) + ∑ i : n, -(D i j * q i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrew]
    exact hrow
  have hz_cone : ∀ j : k, (Dᵀ *ᵥ z) j ≤ 0 := by
    intro j
    have hmul : 0 ≤ M * u j := mul_nonneg hM_pos.le (hu_nn j)
    linarith only [hrow_cone j, hmul]
  have hu_lt_one : ∀ j : k, u j < 1 := by
    intro j
    have hlt := abs_transpose_mulVec_lt_coneScale D p q hp_nn hq_nn hsum_pq j
    have hle : M * u j ≤ |(Dᵀ *ᵥ z) j| := by
      have h1 : M * u j = -(Dᵀ *ᵥ z) j := by linarith only [hrow_cone j]
      rw [h1]
      exact neg_le_abs _
    have hmul_lt : M * u j < M * 1 := by
      rw [mul_one]
      exact lt_of_le_of_lt hle hlt
    exact lt_of_mul_lt_mul_left hmul_lt hM_pos.le
  have hobj_eq : auxC (k := k) c ⬝ᵥ x = -(c ⬝ᵥ z) := by
    simp only [auxC, dotProduct, Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, add_zero,
      neg_mul]
    change (∑ i : n, -(c i * p i)) + ∑ i : n, c i * q i = -(∑ i : n, c i * (p i - q i))
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hrew_p : ∀ i : n, EqualityOrbit.reweight (auxA A D) (auxC (k := k) c) yAux
      (Sum.inl (Sum.inl i)) = -r i + t := by
    intro i
    simp only [EqualityOrbit.reweight, Pi.add_apply, auxA, auxC, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Fintype.sum_sum_type, Fintype.sum_unique, one_mul, neg_mul]
    have hr_i : r i = c i + (∑ a : m, A a i * y a) - ∑ j : k, D i j * w j := by
      simp [r, EqualityOrbit.reweight, Matrix.mulVec, dotProduct]
    have hneg : (∑ a : m, -(A a i * y a)) = -(∑ a : m, A a i * y a) := Finset.sum_neg_distrib
    rw [hr_i]
    dsimp only [y, t, w]
    linarith only [hneg]
  have hrew_q : ∀ i : n, EqualityOrbit.reweight (auxA A D) (auxC (k := k) c) yAux
      (Sum.inl (Sum.inr i)) = r i + t := by
    intro i
    simp only [EqualityOrbit.reweight, Pi.add_apply, auxA, auxC, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Fintype.sum_sum_type, Fintype.sum_unique, one_mul, neg_mul]
    have hr_i : r i = c i + (∑ a : m, A a i * y a) - ∑ j : k, D i j * w j := by
      simp [r, EqualityOrbit.reweight, Matrix.mulVec, dotProduct]
    have hneg : (∑ j : k, -(D i j * w j)) = -(∑ j : k, D i j * w j) := Finset.sum_neg_distrib
    rw [hr_i]
    dsimp only [y, t, w]
    linarith only [hneg]
  have hrew_s : EqualityOrbit.reweight (auxA A D) (auxC (k := k) c) yAux
      (Sum.inr (Sum.inl ())) = t := by
    simp [EqualityOrbit.reweight, auxA, auxC, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, t]
  have hrew_u : ∀ j : k, EqualityOrbit.reweight (auxA A D) (auxC (k := k) c) yAux
      (Sum.inr (Sum.inr j)) = M * w j := by
    intro j
    simp only [EqualityOrbit.reweight, Pi.add_apply, auxA, auxC, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, zero_add,
      Fintype.sum_unique, ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rfl
  have hslack_zero :
      EqualityOrbit.boxSlack (EqualityOrbit.reweight (auxA A D) (auxC (k := k) c) yAux) x = 0 := by
    have hgap := BoxOrbit.sub_dualBound_eq_boxSlack
      (auxA A D) (auxB (m := m) (k := k)) (auxC (k := k) c) yAux hx_opt.1.1
    linarith only [hgap, hdual_eq]
  have hw_nn : ∀ j : k, 0 ≤ w j := by
    intro j
    have hterm_le :
        max (EqualityOrbit.reweight (auxA A D) (auxC (k := k) c) yAux (Sum.inr (Sum.inr j))) 0 *
            x (Sum.inr (Sum.inr j)) +
          max (-EqualityOrbit.reweight (auxA A D) (auxC (k := k) c) yAux (Sum.inr (Sum.inr j))) 0 *
            (1 - x (Sum.inr (Sum.inr j))) ≤
          EqualityOrbit.boxSlack (EqualityOrbit.reweight (auxA A D) (auxC (k := k) c) yAux) x := by
      unfold EqualityOrbit.boxSlack
      exact Finset.single_le_sum
        (f := fun col =>
          max (EqualityOrbit.reweight (auxA A D) (auxC (k := k) c) yAux col) 0 * x col +
            max (-EqualityOrbit.reweight (auxA A D) (auxC (k := k) c) yAux col) 0 * (1 - x col))
        (fun col _ => add_nonneg
          (mul_nonneg (le_max_right _ 0) (hx_opt.1.2 col).1)
          (mul_nonneg (le_max_right _ 0) (sub_nonneg.mpr (hx_opt.1.2 col).2)))
        (Finset.mem_univ (Sum.inr (Sum.inr j)))
    rw [hslack_zero, hrew_u j] at hterm_le
    have h1_nn : 0 ≤ max (M * w j) 0 * u j := mul_nonneg (le_max_right _ 0) (hu_nn j)
    have h1u_pos : 0 < 1 - u j := sub_pos.mpr (hu_lt_one j)
    have h2_nn : 0 ≤ max (-(M * w j)) 0 * (1 - u j) :=
      mul_nonneg (le_max_right _ 0) h1u_pos.le
    have h2_zero : max (-(M * w j)) 0 * (1 - u j) = 0 := by
      dsimp only [u] at h1_nn h2_nn ⊢
      linarith only [hterm_le, h1_nn, h2_nn]
    have hmax_zero : max (-(M * w j)) 0 = 0 := (mul_eq_zero.mp h2_zero).resolve_right h1u_pos.ne'
    have hMw_nn : 0 ≤ M * w j := by
      have hle : -(M * w j) ≤ max (-(M * w j)) 0 := le_max_left _ _
      linarith only [hle, hmax_zero]
    exact nonneg_of_mul_nonneg_right hMw_nn hM_pos
  have hdual_expand :
      BoxOrbit.dualBound (auxA A D) (auxB (m := m) (k := k)) (auxC (k := k) c) yAux =
        ((∑ i : n, min 0 (-r i + t)) + ∑ i : n, min 0 (r i + t)) +
          (min 0 t + ∑ j : k, min 0 (M * w j)) - t := by
    unfold BoxOrbit.dualBound
    have hb_dot : auxB (m := m) (k := k) ⬝ᵥ yAux = t := by
      simp [auxB, dotProduct, Fintype.sum_sum_type, t]
    rw [hb_dot]
    congr 1
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, hrew_p, hrew_q, hrew_s, hrew_u]
  have hsum_p_le : (∑ i : n, min 0 (-r i + t)) ≤ 0 := Finset.sum_nonpos fun _ _ => min_le_left _ _
  have hsum_q_le : (∑ i : n, min 0 (r i + t)) ≤ 0 := Finset.sum_nonpos fun _ _ => min_le_left _ _
  have hsum_u_le : (∑ j : k, min 0 (M * w j)) ≤ 0 := Finset.sum_nonpos fun _ _ => min_le_left _ _
  have hcz_nn : 0 ≤ c ⬝ᵥ z := by
    have hmin_t : min 0 t ≤ t := min_le_right 0 t
    linarith only [hdual_eq, hobj_eq, hdual_expand, hsum_p_le, hsum_q_le, hsum_u_le, hmin_t]
  have hnorm_le : ‖r‖ ≤ c ⬝ᵥ z := by
    rw [pi_norm_le_iff_of_nonneg hcz_nn]
    intro i₀
    rw [Real.norm_eq_abs, abs_le]
    have hp_i₀ : (∑ i : n, min 0 (-r i + t)) ≤ -r i₀ + t := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hrest : ∑ i ∈ Finset.univ.erase i₀, min 0 (-r i + t) ≤ 0 :=
        Finset.sum_nonpos fun _ _ => min_le_left _ _
      have hterm : min 0 (-r i₀ + t) ≤ -r i₀ + t := min_le_right _ _
      linarith only [hrest, hterm]
    have hq_i₀ : (∑ i : n, min 0 (r i + t)) ≤ r i₀ + t := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hrest : ∑ i ∈ Finset.univ.erase i₀, min 0 (r i + t) ≤ 0 :=
        Finset.sum_nonpos fun _ _ => min_le_left _ _
      have hterm : min 0 (r i₀ + t) ≤ r i₀ + t := min_le_right _ _
      linarith only [hrest, hterm]
    have hmin_t0 : min 0 t ≤ 0 := min_le_left 0 t
    constructor
    · linarith only [hdual_eq, hobj_eq, hdual_expand, hsum_p_le, hq_i₀, hmin_t0, hsum_u_le]
    · linarith only [hdual_eq, hobj_eq, hdual_expand, hp_i₀, hsum_q_le, hmin_t0, hsum_u_le]
  have hnorm_ge : c ⬝ᵥ z ≤ ‖r‖ := weak_duality A c D y w z hw_nn hz_ker hz_cone hz_l1
  exact ⟨y, w, z, hw_nn, hz_ker, hz_cone, hz_l1, le_antisymm hnorm_le hnorm_ge⟩

/-- The witnesses `y`, `w`, and `z` give the minimum sup norm, the maximum dual value, and complementary slackness. -/
theorem orbit_cone_minimax [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (c : n → ℝ) (D : Matrix n k ℝ) :
    ∃ (y : m → ℝ) (w : k → ℝ) (z : n → ℝ),
      (∀ j, 0 ≤ w j) ∧
      A *ᵥ z = 0 ∧
      (∀ j, (Dᵀ *ᵥ z) j ≤ 0) ∧
      (∑ i, |z i| ≤ 1) ∧
      ‖EqualityOrbit.reweight A c y - D *ᵥ w‖ = c ⬝ᵥ z ∧
      (∀ (y' : m → ℝ) (w' : k → ℝ), (∀ j, 0 ≤ w' j) →
        ‖EqualityOrbit.reweight A c y - D *ᵥ w‖ ≤
          ‖EqualityOrbit.reweight A c y' - D *ᵥ w'‖) ∧
      (∀ z' : n → ℝ, A *ᵥ z' = 0 → (∀ j, (Dᵀ *ᵥ z') j ≤ 0) → (∑ i, |z' i| ≤ 1) →
        c ⬝ᵥ z' ≤ c ⬝ᵥ z) ∧
      (∀ j, 0 < w j → (Dᵀ *ᵥ z) j = 0) := by
  obtain ⟨y, w, z, hw, hz_ker, hz_cone, hz_l1, heq⟩ := exists_minimax_witnesses A c D
  refine ⟨y, w, z, hw, hz_ker, hz_cone, hz_l1, heq, ?_, ?_, ?_⟩
  · intro y' w' hw'
    rw [heq]
    exact weak_duality A c D y' w' z hw' hz_ker hz_cone hz_l1
  · intro z' hz'_ker hz'_cone hz'_l1
    rw [← heq]
    exact weak_duality A c D y w z' hw hz'_ker hz'_cone hz'_l1
  · exact complementary_slackness A c D y w z hw hz_ker hz_cone hz_l1 heq

/-- The infimum of the sup norm on the cone-shifted orbit is equal to the supremum of feasible dual values. -/
theorem sInf_norm_reweight_sub_eq_sSup [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (c : n → ℝ) (D : Matrix n k ℝ) :
    sInf { v : ℝ | ∃ (y : m → ℝ) (w : k → ℝ),
        (∀ j, 0 ≤ w j) ∧ v = ‖EqualityOrbit.reweight A c y - D *ᵥ w‖ } =
      sSup { v : ℝ | ∃ z : n → ℝ,
        A *ᵥ z = 0 ∧ (∀ j, (Dᵀ *ᵥ z) j ≤ 0) ∧ (∑ i, |z i| ≤ 1) ∧ v = c ⬝ᵥ z } := by
  obtain ⟨y, w, z, hw, hz_ker, hz_cone, hz_l1, heq, hmin, hmax, _⟩ :=
    orbit_cone_minimax A c D
  have hinf :
      sInf { v : ℝ | ∃ (y' : m → ℝ) (w' : k → ℝ),
          (∀ j, 0 ≤ w' j) ∧ v = ‖EqualityOrbit.reweight A c y' - D *ᵥ w'‖ } =
        ‖EqualityOrbit.reweight A c y - D *ᵥ w‖ := by
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨0, ?_⟩ ⟨y, w, hw, rfl⟩
      rintro v ⟨y', w', _, rfl⟩
      exact norm_nonneg _
    · refine le_csInf ⟨‖EqualityOrbit.reweight A c y - D *ᵥ w‖, y, w, hw, rfl⟩ ?_
      rintro v ⟨y', w', hw', rfl⟩
      exact hmin y' w' hw'
  have hsup :
      sSup { v : ℝ | ∃ z' : n → ℝ,
          A *ᵥ z' = 0 ∧ (∀ j, (Dᵀ *ᵥ z') j ≤ 0) ∧ (∑ i, |z' i| ≤ 1) ∧ v = c ⬝ᵥ z' } =
        c ⬝ᵥ z := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨c ⬝ᵥ z, z, hz_ker, hz_cone, hz_l1, rfl⟩ ?_
      rintro v ⟨z', hz'_ker, hz'_cone, hz'_l1, rfl⟩
      exact hmax z' hz'_ker hz'_cone hz'_l1
    · refine le_csSup ?_ ⟨z, hz_ker, hz_cone, hz_l1, rfl⟩
      refine ⟨c ⬝ᵥ z, ?_⟩
      rintro v ⟨z', hz'_ker, hz'_cone, hz'_l1, rfl⟩
      exact hmax z' hz'_ker hz'_cone hz'_l1
  rw [hinf, hsup, heq]

end Minimax

end OrbitCone

#print axioms OrbitCone.weak_duality
#print axioms OrbitCone.complementary_slackness
#print axioms OrbitCone.exists_minimax_witnesses
#print axioms OrbitCone.orbit_cone_minimax
#print axioms OrbitCone.sInf_norm_reweight_sub_eq_sSup
