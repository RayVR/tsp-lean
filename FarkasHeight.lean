import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import RationalFarkas

open scoped BigOperators Matrix

namespace FarkasHeight

section DeterminantBounds

variable {ι : Type*}

/-- If `r ≤ n`, then `r! * H^r` is less than or equal to `n! * (max 1 H)^n`. -/
theorem factorial_mul_pow_le (r n H : ℕ) (hr : r ≤ n) :
    r.factorial * H ^ r ≤ n.factorial * (max 1 H) ^ n := by
  have hfac : r.factorial ≤ n.factorial := Nat.factorial_le hr
  have hpow1 : H ^ r ≤ (max 1 H) ^ r := Nat.pow_le_pow_left (le_max_right 1 H) r
  have hpow2 : (max 1 H) ^ r ≤ (max 1 H) ^ n :=
    Nat.pow_le_pow_right (le_max_left 1 H) hr
  exact Nat.mul_le_mul hfac (hpow1.trans hpow2)

/-- The absolute value of an integer determinant is less than or equal to `n! * H^n`.
This holds when each entry of `M` has absolute value less than or equal to `H`. -/
theorem abs_det_le_factorial_mul_pow [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (H : ℤ)
    (hM : ∀ i j : ι, |M i j| ≤ H) :
    |M.det| ≤ ((Fintype.card ι).factorial : ℤ) * H ^ Fintype.card ι := by
  rw [Matrix.det_apply']
  calc
    |∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℤ) * ∏ i : ι, M (σ i) i|
        ≤ ∑ σ : Equiv.Perm ι, |(Equiv.Perm.sign σ : ℤ) * ∏ i : ι, M (σ i) i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm ι, H ^ Fintype.card ι := by
      refine Finset.sum_le_sum fun σ _ => ?_
      have hsign : |(Equiv.Perm.sign σ : ℤ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hneg1
        · simp [h1]
        · simp [hneg1]
      rw [abs_mul, hsign, one_mul, Finset.abs_prod]
      calc
        ∏ i : ι, |M (σ i) i| ≤ ∏ _i : ι, H :=
          Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => hM (σ i) i)
        _ = H ^ Fintype.card ι := by
          rw [Finset.prod_const, Finset.card_univ]
    _ = ((Fintype.card ι).factorial : ℤ) * H ^ Fintype.card ι := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

/-- The `natAbs` of an integer determinant is less than or equal to `n! * H^n`. -/
theorem natAbs_det_le_factorial_mul_pow [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (H : ℕ)
    (hM : ∀ i j : ι, |M i j| ≤ (H : ℤ)) :
    M.det.natAbs ≤ (Fintype.card ι).factorial * H ^ Fintype.card ι := by
  have habs := abs_det_le_factorial_mul_pow M (H : ℤ) hM
  have hcast : ((M.det.natAbs : ℕ) : ℤ) ≤
      (((Fintype.card ι).factorial * H ^ Fintype.card ι : ℕ) : ℤ) := by
    simpa [Int.natCast_natAbs] using habs
  exact Int.ofNat_le.mp hcast

/-- Each entry of `M.cramer v` has absolute value less than or equal to `n! * H^n`. -/
theorem abs_cramer_le_factorial_mul_pow [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (v : ι → ℤ) (H : ℤ)
    (hM : ∀ i j : ι, |M i j| ≤ H)
    (hv : ∀ i : ι, |v i| ≤ H)
    (j : ι) :
    |M.cramer v j| ≤ ((Fintype.card ι).factorial : ℤ) * H ^ Fintype.card ι := by
  rw [Matrix.cramer_apply]
  refine abs_det_le_factorial_mul_pow (M.updateCol j v) H ?_
  intro i k
  by_cases hk : k = j
  · subst hk
    simpa [Matrix.updateCol_self] using hv i
  · simpa [Matrix.updateCol_ne hk] using hM i k

/-- Each entry of `M.cramer v` has `natAbs` less than or equal to `n! * H^n`. -/
theorem natAbs_cramer_le_factorial_mul_pow [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (v : ι → ℤ) (H : ℕ)
    (hM : ∀ i j : ι, |M i j| ≤ (H : ℤ))
    (hv : ∀ i : ι, |v i| ≤ (H : ℤ))
    (j : ι) :
    (M.cramer v j).natAbs ≤ (Fintype.card ι).factorial * H ^ Fintype.card ι := by
  have habs := abs_cramer_le_factorial_mul_pow M v (H : ℤ) hM hv j
  have hcast : (((M.cramer v j).natAbs : ℕ) : ℤ) ≤
      (((Fintype.card ι).factorial * H ^ Fintype.card ι : ℕ) : ℤ) := by
    simpa [Int.natCast_natAbs] using habs
  exact Int.ofNat_le.mp hcast

end DeterminantBounds

section PruningAndSubmatrix

variable {n k r R : Type*}

private lemma mulVec_eq_sum_smul_col [Fintype k] [CommSemiring R]
    (D : Matrix n k R) (v : k → R) :
    D *ᵥ v = ∑ j : k, v j • fun i : n => D i j := by
  funext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, smul_eq_mul, mul_comm]

private lemma exists_cone_dep_dir
    [Fintype n] [Fintype k] [DecidableEq k]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (D : Matrix n k R) (w : k → R)
    (hdep : ¬ LinearIndependent R (fun j : Function.support w => fun i : n => D i j.1)) :
    ∃ d : k → R,
      (∀ j : k, w j = 0 → d j = 0) ∧
      D *ᵥ d = 0 ∧
      ∃ j ∈ Finset.univ.filter fun j : k => w j ≠ 0, 0 < d j := by
  classical
  have hnot_all : ¬ (∀ g : Function.support w → R,
      ∑ j : Function.support w, g j • (fun i : n => D i j.1) = 0 →
        ∀ j : Function.support w, g j = 0) := by
    intro hall
    exact hdep (Fintype.linearIndependent_iff.mpr hall)
  push_neg at hnot_all
  rcases hnot_all with ⟨g, hsum, j₀, hj₀_ne⟩
  let d₀ : k → R := fun j => if h : j ∈ Function.support w then g ⟨j, h⟩ else 0
  have hd₀_off : ∀ j : k, w j = 0 → d₀ j = 0 := by
    intro j hj
    have hnot : j ∉ Function.support w := by simp [Function.mem_support, hj]
    exact dif_neg hnot
  have hDd₀ : D *ᵥ d₀ = 0 := by
    rw [mulVec_eq_sum_smul_col]
    have hfilter : ∑ j : k, d₀ j • (fun i : n => D i j) =
        ∑ j ∈ Finset.univ.filter (fun j : k => w j ≠ 0), d₀ j • (fun i : n => D i j) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro j _ hjnot
      have hw0 : w j = 0 := by simpa using hjnot
      simp [hd₀_off j hw0]
    have hbij : ∑ j : Function.support w, g j • (fun i : n => D i j.1) =
        ∑ j ∈ Finset.univ.filter (fun j : k => w j ≠ 0), d₀ j • (fun i : n => D i j) := by
      refine Finset.sum_bij (fun (j : Function.support w) _ => j.1)
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun j hj => ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
        (fun j _ => ?_)
      simp only [d₀, dif_pos j.2]
    rw [hfilter, ← hbij, hsum]
  have hj₀S : j₀.1 ∈ Finset.univ.filter fun j : k => w j ≠ 0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, j₀.2⟩
  have hd₀_j₀ : d₀ j₀.1 = g j₀ := dif_pos j₀.2
  rcases lt_or_gt_of_ne (hd₀_j₀.symm ▸ hj₀_ne) with hlt0 | hgt0
  · refine ⟨-d₀, fun j hj => by simp [hd₀_off j hj], ?_, j₀.1, hj₀S, neg_pos.mpr hlt0⟩
    rw [Matrix.mulVec_neg, hDd₀, neg_zero]
  · exact ⟨d₀, hd₀_off, hDd₀, j₀.1, hj₀S, hgt0⟩

/-- A nonnegative representation uses linearly independent columns after removal of redundant terms.
Its support is a subset of the original support. -/
theorem prune_cone_linearIndependent
    [Fintype n] [Fintype k]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (D : Matrix n k R) (c : n → R) (w₀ : k → R)
    (hw₀ : ∀ j : k, 0 ≤ w₀ j)
    (heq₀ : D *ᵥ w₀ = c) :
    ∃ w : k → R,
      (∀ j : k, 0 ≤ w j) ∧
      D *ᵥ w = c ∧
      Function.support w ⊆ Function.support w₀ ∧
      LinearIndependent R (fun j : Function.support w => fun i : n => D i j.1) := by
  classical
  suffices hmain :
      ∀ N : ℕ, ∀ w : k → R,
        (Finset.univ.filter fun j : k => w j ≠ 0).card ≤ N →
        (∀ j : k, 0 ≤ w j) →
        D *ᵥ w = c →
        ∃ w' : k → R,
          (∀ j : k, 0 ≤ w' j) ∧
          D *ᵥ w' = c ∧
          Function.support w' ⊆ Function.support w ∧
          LinearIndependent R (fun j : Function.support w' => fun i : n => D i j.1) by
    exact hmain (Finset.univ.filter fun j : k => w₀ j ≠ 0).card w₀ le_rfl hw₀ heq₀
  intro N
  induction N with
  | zero =>
    intro w hcard hw heq
    have hEmpty : IsEmpty (Function.support w) := by
      refine ⟨fun j => ?_⟩
      have hmem : j.1 ∈ Finset.univ.filter fun x : k => w x ≠ 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
      have hpos : 0 < (Finset.univ.filter fun x : k => w x ≠ 0).card :=
        Finset.card_pos.mpr ⟨j.1, hmem⟩
      omega
    exact ⟨w, hw, heq, subset_rfl, linearIndependent_empty_type⟩
  | succ N ih =>
    intro w hcard hw heq
    by_cases hli : LinearIndependent R (fun j : Function.support w => fun i : n => D i j.1)
    · exact ⟨w, hw, heq, subset_rfl, hli⟩
    · let S : Finset k := Finset.univ.filter fun j : k => w j ≠ 0
      obtain ⟨d, hd_off, hDd, j₀, hj₀S, hj₀_pos⟩ := exists_cone_dep_dir D w hli
      let P : Finset k := S.filter fun j => 0 < d j
      have hP_ne : P.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨hj₀S, hj₀_pos⟩⟩
      let ratio : k → R := fun j => w j / d j
      let t : R := (P.image ratio).min' (hP_ne.image ratio)
      have ht_mem : t ∈ P.image ratio := Finset.min'_mem (P.image ratio) (hP_ne.image ratio)
      obtain ⟨jStar, hjStar_P, ht_eq⟩ := Finset.mem_image.mp ht_mem
      have ht_le : ∀ j ∈ P, t ≤ ratio j := fun j hj =>
        Finset.min'_le _ _ (Finset.mem_image_of_mem ratio hj)
      have ht_pos : 0 < t := by
        rcases Finset.mem_filter.mp hjStar_P with ⟨hjStar_S, hd_pos⟩
        have hw_ne : w jStar ≠ 0 := (Finset.mem_filter.mp hjStar_S).2
        have hw_pos : 0 < w jStar := lt_of_le_of_ne (hw jStar) hw_ne.symm
        rw [← ht_eq]
        exact div_pos hw_pos hd_pos
      let w₁ : k → R := w - t • d
      have hw₁_nn : ∀ j : k, 0 ≤ w₁ j := by
        intro j
        change 0 ≤ w j - t * d j
        by_cases hjS : j ∈ S
        · rcases le_or_gt (d j) 0 with hd_le | hd_pos
          · have hmul : t * d j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hd_le
            linarith [hw j]
          · have hjP : j ∈ P := Finset.mem_filter.mpr ⟨hjS, hd_pos⟩
            have hle := ht_le j hjP
            have hmul : t * d j ≤ w j := by
              have h := mul_le_mul_of_nonneg_right hle hd_pos.le
              dsimp only [ratio] at h
              rwa [div_mul_cancel₀ _ hd_pos.ne'] at h
            linarith
        · have hw0 : w j = 0 := by simpa [S] using hjS
          rw [hw0, hd_off j hw0, mul_zero, sub_zero]
      have heq₁ : D *ᵥ w₁ = c := by
        simp only [w₁, Matrix.mulVec_sub, Matrix.mulVec_smul, hDd, smul_zero, sub_zero, heq]
      have hsupp_sub : (Finset.univ.filter fun j : k => w₁ j ≠ 0) ⊆ S := by
        intro j hj
        have hw₁_ne : w₁ j ≠ 0 := (Finset.mem_filter.mp hj).2
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        intro hw0
        apply hw₁_ne
        simp [w₁, hw0, hd_off j hw0]
      have hjStar_zero : w₁ jStar = 0 := by
        rcases Finset.mem_filter.mp hjStar_P with ⟨_, hd_pos⟩
        change w jStar - t * d jStar = 0
        rw [← ht_eq]
        dsimp only [ratio]
        rw [div_mul_cancel₀ _ hd_pos.ne', sub_self]
      have hssub : (Finset.univ.filter fun j : k => w₁ j ≠ 0) ⊂ S := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hsupp_sub, fun hEq => ?_⟩
        have hmem : jStar ∈ Finset.univ.filter fun j : k => w₁ j ≠ 0 := by
          rw [hEq]
          exact (Finset.mem_filter.mp hjStar_P).1
        exact (Finset.mem_filter.mp hmem).2 hjStar_zero
      have hlt_card : (Finset.univ.filter fun j : k => w₁ j ≠ 0).card < S.card :=
        Finset.card_lt_card hssub
      have hcard₁ : (Finset.univ.filter fun j : k => w₁ j ≠ 0).card ≤ N := by
        dsimp only [S] at hlt_card
        omega
      obtain ⟨w', hw'_nn, heq', hsupp', hli'⟩ := ih w₁ hcard₁ hw₁_nn heq₁
      refine ⟨w', hw'_nn, heq', ?_, hli'⟩
      intro j hj
      have hj₁ : j ∈ Function.support w₁ := hsupp' hj
      intro hw0
      exact hj₁ (by simp [w₁, hw0, hd_off j hw0])

/-- If the columns of `B` are linearly independent, then a square row submatrix of `B`
has a nonzero determinant. -/
theorem exists_nonsingular_row_submatrix
    [Fintype n] [Fintype r] [DecidableEq r] [Field R]
    (B : Matrix n r R)
    (hcol : LinearIndependent R (fun j : r => fun i : n => B i j)) :
    ∃ rowIdx : r → n,
      Function.Injective rowIdx ∧ (B.submatrix rowIdx id).det ≠ 0 := by
  classical
  have hinj : Function.Injective B.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hsum : ∑ j : r, v j • (fun i : n => B i j) = 0 := by
      rw [← mulVec_eq_sum_smul_col]
      exact hv
    exact funext (Fintype.linearIndependent_iff.mp hcol v hsum)
  have hrank : B.rank = Fintype.card r := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi]
  have hrankT : Bᵀ.rank = Fintype.card r := by
    rw [Matrix.rank_transpose, hrank]
  have hrangeT : LinearMap.range Bᵀ.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank, hrankT, Module.finrank_pi]
  have hspan : (⊤ : Submodule R (r → R)) ≤ Submodule.span R (Set.range B) := by
    rw [← hrangeT]
    rintro v ⟨u, rfl⟩
    have hvec : Bᵀ *ᵥ u = ∑ i : n, u i • B i := by
      funext j
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, smul_eq_mul, mul_comm]
    rw [show Bᵀ.mulVecLin u = Bᵀ *ᵥ u from rfl, hvec]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨I, b, hsub⟩ :
      ∃ (I : Set (r → R)) (b : Basis I R (r → R)), Set.range b ⊆ Set.range B :=
    ⟨_, Basis.ofSpan (K := R) (V := r → R) hspan, Basis.ofSpan_subset hspan⟩
  have hfin_range : (Set.range B).Finite := Set.finite_range B
  have hfin_idx : Finite I := by
    letI : Finite (Set.range B) := hfin_range.to_subtype
    refine Finite.of_injective (fun x : I => (⟨b x, hsub ⟨x, rfl⟩⟩ : Set.range B)) ?_
    intro x y hxy
    exact b.linearIndependent.injective (congrArg Subtype.val hxy)
  letI : Fintype I := Fintype.ofFinite I
  have hcard_eq : Fintype.card r = Fintype.card I := by
    have hfin := Module.finrank_eq_card_basis b
    rw [Module.finrank_pi] at hfin
    exact hfin
  let e : r ≃ I := Fintype.equivOfCardEq hcard_eq
  have hmem_range : ∀ s : r, (b (e s)) ∈ Set.range B := fun s => hsub ⟨e s, rfl⟩
  let rowIdx : r → n := fun s => Classical.choose (hmem_range s)
  have hrow_eq : ∀ s : r, B (rowIdx s) = b (e s) :=
    fun s => Classical.choose_spec (hmem_range s)
  let M : Matrix r r R := B.submatrix rowIdx id
  have hM_rows_li : LinearIndependent R (fun s : r => M s) := by
    have hfun : (fun s : r => M s) = fun s : r => b (e s) := by
      funext s
      exact hrow_eq s
    rw [hfun]
    exact b.linearIndependent.comp e e.injective
  have hMT_det : Mᵀ.det ≠ 0 := by
    intro hzero
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff_aux.mpr hzero
    have hsum : ∑ s : r, v s • M s = 0 := by
      have hvec : Mᵀ *ᵥ v = ∑ s : r, v s • M s := by
        simpa [Matrix.transpose_apply] using mulVec_eq_sum_smul_col Mᵀ v
      rw [← hvec]
      exact hv_mul
    have hv0 : v = 0 := funext (Fintype.linearIndependent_iff.mp hM_rows_li v hsum)
    exact hv_ne hv0
  have hM_det : M.det ≠ 0 := by
    rwa [← Matrix.det_transpose]
  have hrow_inj : Function.Injective rowIdx := by
    intro s t hst
    exact hM_rows_li.injective (show M s = M t by
      change B (rowIdx s) = B (rowIdx t)
      rw [hst])
  exact ⟨rowIdx, hrow_inj, hM_det⟩

/-- If the active columns of `D` are linearly independent, then the support size of `w`
is less than or equal to `D.rank`. -/
theorem ncard_support_le_rank
    [Fintype n] [Fintype k] [Field R]
    (D : Matrix n k R) (w : k → R)
    (hli : LinearIndependent R (fun j : Function.support w => fun i : n => D i j.1)) :
    Set.ncard (Function.support w) ≤ D.rank := by
  classical
  let extS : (Function.support w → R) →ₗ[R] (k → R) :=
    { toFun := fun u j => if h : j ∈ Function.support w then u ⟨j, h⟩ else 0
      map_add' := fun u v => by
        funext j
        by_cases h : j ∈ Function.support w
        · simp only [Pi.add_apply, dif_pos h]
        · simp only [Pi.add_apply, dif_neg h, add_zero]
      map_smul' := fun a u => by
        funext j
        by_cases h : j ∈ Function.support w
        · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, dif_pos h]
        · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, dif_neg h, mul_zero] }
  let ψ : (Function.support w → R) →ₗ[R] LinearMap.range D.mulVecLin :=
    D.mulVecLin.rangeRestrict.comp extS
  have hinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have hmul : D *ᵥ extS u = 0 := congrArg Subtype.val hu
    have hsum : ∑ j : Function.support w, u j • (fun i : n => D i j.1) = 0 := by
      rw [mulVec_eq_sum_smul_col] at hmul
      have hfilter : ∑ j : k, extS u j • (fun i : n => D i j) =
          ∑ j ∈ Finset.univ.filter (fun j : k => w j ≠ 0),
            extS u j • (fun i : n => D i j) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro j _ hjnot
        have hnot : j ∉ Function.support w := by simpa [Function.mem_support] using hjnot
        simp only [extS, LinearMap.coe_mk, AddHom.coe_mk, dif_neg hnot, zero_smul]
      have hbij : ∑ j : Function.support w, u j • (fun i : n => D i j.1) =
          ∑ j ∈ Finset.univ.filter (fun j : k => w j ≠ 0),
            extS u j • (fun i : n => D i j) := by
        refine Finset.sum_bij (fun (j : Function.support w) _ => j.1)
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun j hj => ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
          (fun j _ => ?_)
        simp only [extS, LinearMap.coe_mk, AddHom.coe_mk, dif_pos j.2]
      rw [hbij, ← hfilter, hmul]
    exact funext (Fintype.linearIndependent_iff.mp hli u hsum)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi, ← Matrix.rank] at hle
  have hncard : Set.ncard (Function.support w) = Fintype.card (Function.support w) :=
    Set.ncard_eq_toFinset_card' (Function.support w) |>.trans (by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun j => by simp))
  simpa [hncard] using hle

end PruningAndSubmatrix

section IntegralConeHeight

variable {m n k : Type*}

/-- Cast an integer matrix to a rational matrix for each entry. -/
def castIntMatrix (A : Matrix m n ℤ) : Matrix m n ℚ :=
  A.map ((↑) : ℤ → ℚ)

/-- Cast an integer vector to a rational vector for each entry. -/
def castIntVec (v : n → ℤ) : n → ℚ :=
  fun i => (v i : ℚ)

private lemma castIntMatrix_eq_mapRingHom (A : Matrix m n ℤ) :
    castIntMatrix A = A.map (Int.castRingHom ℚ) := rfl

private lemma det_castIntMatrix [Fintype n] [DecidableEq n] (M : Matrix n n ℤ) :
    (castIntMatrix M).det = (M.det : ℚ) := by
  rw [castIntMatrix_eq_mapRingHom]
  simpa using ((Int.castRingHom ℚ).map_det M).symm

private lemma cramer_castIntMatrix [Fintype n] [DecidableEq n]
    (M : Matrix n n ℤ) (v : n → ℤ) (j : n) :
    (castIntMatrix M).cramer (castIntVec v) j = (M.cramer v j : ℚ) := by
  rw [Matrix.cramer_apply, Matrix.cramer_apply]
  have hupd : (castIntMatrix M).updateCol j (castIntVec v) =
      castIntMatrix (M.updateCol j v) := by
    ext i l
    by_cases hl : l = j
    · subst hl
      simp [castIntMatrix, castIntVec]
    · simp [castIntMatrix, Matrix.updateCol_ne hl]
  rw [hupd, det_castIntMatrix]

private lemma cramer_mulVec_self [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (M : Matrix n n R) (x : n → R) :
    M.cramer (M *ᵥ x) = M.det • x := by
  rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec_assoc, Matrix.one_mulVec]

/-- Independent active columns give one denominator for all rational cone weights.
The positive denominator and all numerators are at most `r! * H^r`. -/
theorem bounded_weights_of_linearIndependent
    [Fintype n] [Fintype k]
    (D : Matrix n k ℤ) (c : n → ℤ) (H : ℕ)
    (hD : ∀ i j, |D i j| ≤ (H : ℤ))
    (hc : ∀ i, |c i| ≤ (H : ℤ))
    (w : k → ℚ)
    (hw : ∀ j : k, 0 ≤ w j)
    (heq : castIntMatrix D *ᵥ w = castIntVec c)
    (hli : LinearIndependent ℚ (fun j : Function.support w => fun i : n => castIntMatrix D i j.1)) :
    ∃ (b : ℕ) (p : k → ℕ),
      0 < b ∧
      (∀ j : k, w j = (p j : ℚ) / (b : ℚ)) ∧
      D *ᵥ (fun j => (p j : ℤ)) = (b : ℤ) • c ∧
      b ≤ (Set.ncard (Function.support w)).factorial * H ^ Set.ncard (Function.support w) ∧
      (∀ j : k, p j ≤
        (Set.ncard (Function.support w)).factorial * H ^ Set.ncard (Function.support w)) := by
  classical
  let Bz : Matrix n (Function.support w) ℤ := D.submatrix id Subtype.val
  let Bq : Matrix n (Function.support w) ℚ := castIntMatrix Bz
  have hcol : LinearIndependent ℚ (fun j : Function.support w => fun i : n => Bq i j) := hli
  obtain ⟨rowIdx, _, hM_det_ne⟩ := exists_nonsingular_row_submatrix Bq hcol
  let Mz : Matrix (Function.support w) (Function.support w) ℤ := Bz.submatrix rowIdx id
  let Mq : Matrix (Function.support w) (Function.support w) ℚ := castIntMatrix Mz
  have hMq_eq : Mq = Bq.submatrix rowIdx id := rfl
  have hMz_det_cast : Mq.det = (Mz.det : ℚ) := det_castIntMatrix Mz
  have hMz_det_ne : Mz.det ≠ 0 := by
    intro h0
    apply hM_det_ne
    rw [← hMq_eq, hMz_det_cast, h0, Int.cast_zero]
  let cz : Function.support w → ℤ := fun s => c (rowIdx s)
  let ws : Function.support w → ℚ := fun s => w s.1
  have hMq_mul : Mq *ᵥ ws = castIntVec cz := by
    funext s
    have hi := congrFun heq (rowIdx s)
    have hfilter : (castIntMatrix D *ᵥ w) (rowIdx s) =
        ∑ j ∈ Finset.univ.filter (fun j : k => w j ≠ 0),
          castIntMatrix D (rowIdx s) j * w j := by
      simp only [Matrix.mulVec, dotProduct]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro j _ hjnot
      have hw0 : w j = 0 := by simpa using hjnot
      simp [hw0]
    have hbij : (Mq *ᵥ ws) s =
        ∑ j ∈ Finset.univ.filter (fun j : k => w j ≠ 0),
          castIntMatrix D (rowIdx s) j * w j := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_bij (fun (j : Function.support w) _ => j.1)
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun j hj => ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
        (fun j _ => rfl)
    rw [hbij, ← hfilter, hi]
    rfl
  have hcramer : Mq.det • ws = Mq.cramer (castIntVec cz) := by
    rw [← hMq_mul, cramer_mulVec_self]
  have hcard_eq : Fintype.card (Function.support w) = Set.ncard (Function.support w) := by
    symm
    exact Set.ncard_eq_toFinset_card' (Function.support w) |>.trans (by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun j => by simp))
  let b : ℕ := Mz.det.natAbs
  have hb_pos : 0 < b := Int.natAbs_pos.mpr hMz_det_ne
  let p : k → ℕ := fun j =>
    if h : j ∈ Function.support w then (Mz.cramer cz ⟨j, h⟩).natAbs else 0
  have hw_eq : ∀ j : k, w j = (p j : ℚ) / (b : ℚ) := by
    intro j
    by_cases hj : j ∈ Function.support w
    · have hmul_j : (Mz.det : ℚ) * w j = (Mz.cramer cz ⟨j, hj⟩ : ℚ) := by
        have h1 := congrFun hcramer ⟨j, hj⟩
        simpa only [Pi.smul_apply, smul_eq_mul, ws, hMz_det_cast, Mq, cramer_castIntMatrix] using h1
      have hdiv : w j = (Mz.cramer cz ⟨j, hj⟩ : ℚ) / (Mz.det : ℚ) := by
        have hdetQ : (Mz.det : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hMz_det_ne
        exact (eq_div_iff hdetQ).mpr (by rw [mul_comm]; exact hmul_j)
      have habs : w j = |(Mz.cramer cz ⟨j, hj⟩ : ℚ)| / |(Mz.det : ℚ)| := by
        calc
          w j = |w j| := (abs_of_nonneg (hw j)).symm
          _ = |(Mz.cramer cz ⟨j, hj⟩ : ℚ) / (Mz.det : ℚ)| := by rw [hdiv]
          _ = |(Mz.cramer cz ⟨j, hj⟩ : ℚ)| / |(Mz.det : ℚ)| := abs_div _ _
      rw [habs]
      simp only [p, b, hj, ↓reduceDIte, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    · have hw0 : w j = 0 := by simpa [Function.mem_support] using hj
      simp [p, hj, hw0]
  have hint_eq : D *ᵥ (fun j => (p j : ℤ)) = (b : ℤ) • c := by
    funext i
    have hq_i : ((D *ᵥ (fun j => (p j : ℤ))) i : ℚ) = (((b : ℤ) • c) i : ℚ) := by
      have hi := congrFun heq i
      have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
      have hmul : (castIntMatrix D *ᵥ w) i * (b : ℚ) = castIntVec c i * (b : ℚ) := by
        rw [hi]
      have hlhs : (castIntMatrix D *ᵥ w) i * (b : ℚ) =
          ((D *ᵥ (fun j => (p j : ℤ))) i : ℚ) := by
        simp only [Matrix.mulVec, dotProduct, castIntMatrix, Matrix.map_apply,
          Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hw_eq j, mul_assoc, div_mul_cancel₀ _ hbQ]
      rw [← hlhs, hmul]
      simp [castIntVec, mul_comm]
    exact Int.cast_injective hq_i
  have hMz_bound : ∀ s t : Function.support w, |Mz s t| ≤ (H : ℤ) :=
    fun s t => hD (rowIdx s) t.1
  have hcz_bound : ∀ s : Function.support w, |cz s| ≤ (H : ℤ) :=
    fun s => hc (rowIdx s)
  have hb_bound : b ≤
      (Set.ncard (Function.support w)).factorial * H ^ Set.ncard (Function.support w) := by
    rw [← hcard_eq]
    exact natAbs_det_le_factorial_mul_pow Mz H hMz_bound
  have hp_bound : ∀ j : k, p j ≤
      (Set.ncard (Function.support w)).factorial * H ^ Set.ncard (Function.support w) := by
    intro j
    by_cases hj : j ∈ Function.support w
    · simp only [p, hj, ↓reduceDIte]
      rw [← hcard_eq]
      exact natAbs_cramer_le_factorial_mul_pow Mz cz H hMz_bound hcz_bound ⟨j, hj⟩
    · simp only [p, dif_neg hj]
      exact Nat.zero_le _
  exact ⟨b, p, hb_pos, hw_eq, hint_eq, hb_bound, hp_bound⟩

/-- A cone witness for integral data gives an equivalent witness with independent active columns.
Its denominator and all numerators are at most `n! * (max 1 H)^n`. -/
theorem exists_bounded_cone_certificate_linearIndependent
    [Fintype n] [Fintype k]
    (D : Matrix n k ℤ) (c : n → ℤ) (H : ℕ)
    (hD : ∀ i j, |D i j| ≤ (H : ℤ))
    (hc : ∀ i, |c i| ≤ (H : ℤ))
    (w₀ : k → ℚ)
    (hw₀ : ∀ j : k, 0 ≤ w₀ j)
    (heq₀ : castIntMatrix D *ᵥ w₀ = castIntVec c) :
    ∃ (b : ℕ) (p : k → ℕ) (w : k → ℚ),
      0 < b ∧
      (∀ j : k, w j = (p j : ℚ) / (b : ℚ)) ∧
      (∀ j : k, 0 ≤ w j) ∧
      castIntMatrix D *ᵥ w = castIntVec c ∧
      D *ᵥ (fun j => (p j : ℤ)) = (b : ℤ) • c ∧
      Function.support w ⊆ Function.support w₀ ∧
      LinearIndependent ℚ (fun j : Function.support w => fun i : n => castIntMatrix D i j.1) ∧
      Set.ncard (Function.support w) ≤ (castIntMatrix D).rank ∧
      Set.ncard (Function.support w) ≤ Fintype.card n ∧
      b ≤ (Set.ncard (Function.support w)).factorial * H ^ Set.ncard (Function.support w) ∧
      (∀ j : k, p j ≤
        (Set.ncard (Function.support w)).factorial * H ^ Set.ncard (Function.support w)) ∧
      b ≤ (Fintype.card n).factorial * (max 1 H) ^ Fintype.card n ∧
      (∀ j : k, p j ≤ (Fintype.card n).factorial * (max 1 H) ^ Fintype.card n) := by
  obtain ⟨w, hw, heq, hsupp, hli⟩ :=
    prune_cone_linearIndependent (castIntMatrix D) (castIntVec c) w₀ hw₀ heq₀
  obtain ⟨b, p, hb_pos, hw_eq, hint_eq, hb_r, hp_r⟩ :=
    bounded_weights_of_linearIndependent D c H hD hc w hw heq hli
  have hncard_rk : Set.ncard (Function.support w) ≤ (castIntMatrix D).rank :=
    ncard_support_le_rank (castIntMatrix D) w hli
  have hncard_n : Set.ncard (Function.support w) ≤ Fintype.card n :=
    hncard_rk.trans (Matrix.rank_le_card_height (castIntMatrix D))
  have hmono :
      (Set.ncard (Function.support w)).factorial * H ^ Set.ncard (Function.support w) ≤
        (Fintype.card n).factorial * (max 1 H) ^ Fintype.card n :=
    factorial_mul_pow_le _ _ H hncard_n
  exact ⟨b, p, w, hb_pos, hw_eq, hw, heq, hint_eq, hsupp, hli, hncard_rk, hncard_n,
    hb_r, hp_r, hb_r.trans hmono, fun j => (hp_r j).trans hmono⟩

/-- A rational witness for integer data of magnitude at most `H` has a sparse replacement.
Its support has size at most `n`.
Its denominator and all numerators are at most `n! * (max 1 H)^n`. -/
theorem exists_bounded_cone_certificate
    [Fintype n] [Fintype k]
    (D : Matrix n k ℤ) (c : n → ℤ) (H : ℕ)
    (hD : ∀ i j, |D i j| ≤ (H : ℤ))
    (hc : ∀ i, |c i| ≤ (H : ℤ))
    (w₀ : k → ℚ)
    (hw₀ : ∀ j : k, 0 ≤ w₀ j)
    (heq₀ : castIntMatrix D *ᵥ w₀ = castIntVec c) :
    ∃ (b : ℕ) (p : k → ℕ) (w : k → ℚ),
      0 < b ∧
      (∀ j : k, w j = (p j : ℚ) / (b : ℚ)) ∧
      (∀ j : k, 0 ≤ w j) ∧
      castIntMatrix D *ᵥ w = castIntVec c ∧
      D *ᵥ (fun j => (p j : ℤ)) = (b : ℤ) • c ∧
      Function.support w ⊆ Function.support w₀ ∧
      Set.ncard (Function.support w) ≤ (castIntMatrix D).rank ∧
      Set.ncard (Function.support w) ≤ Fintype.card n ∧
      b ≤ (Set.ncard (Function.support w)).factorial * H ^ Set.ncard (Function.support w) ∧
      (∀ j : k, p j ≤
        (Set.ncard (Function.support w)).factorial * H ^ Set.ncard (Function.support w)) ∧
      b ≤ (Fintype.card n).factorial * (max 1 H) ^ Fintype.card n ∧
      (∀ j : k, p j ≤ (Fintype.card n).factorial * (max 1 H) ^ Fintype.card n) := by
  obtain ⟨b, p, w, hb_pos, hw_eq, hw, heq, hint_eq, hsupp, _, hncard_rk, hncard_n,
    hb_r, hp_r, hb_n, hp_n⟩ :=
    exists_bounded_cone_certificate_linearIndependent D c H hD hc w₀ hw₀ heq₀
  exact ⟨b, p, w, hb_pos, hw_eq, hw, heq, hint_eq, hsupp, hncard_rk, hncard_n,
    hb_r, hp_r, hb_n, hp_n⟩

/-- A real cone witness for integer data gives a sparse rational certificate.
Its denominator and all numerators are at most `n! * (max 1 H)^n`. -/
theorem exists_bounded_cone_certificate_of_real_witness
    [Fintype n] [Fintype k]
    (D : Matrix n k ℤ) (c : n → ℤ) (H : ℕ)
    (hD : ∀ i j, |D i j| ≤ (H : ℤ))
    (hc : ∀ i, |c i| ≤ (H : ℤ))
    (wR : k → ℝ)
    (hwR : ∀ j : k, 0 ≤ wR j)
    (heqR : RationalOrbit.castMatrix (castIntMatrix D) *ᵥ wR =
      RationalOrbit.castVec (castIntVec c)) :
    ∃ (b : ℕ) (p : k → ℕ) (w : k → ℚ),
      0 < b ∧
      (∀ j : k, w j = (p j : ℚ) / (b : ℚ)) ∧
      (∀ j : k, 0 ≤ w j) ∧
      castIntMatrix D *ᵥ w = castIntVec c ∧
      D *ᵥ (fun j => (p j : ℤ)) = (b : ℤ) • c ∧
      Set.ncard (Function.support w) ≤ (castIntMatrix D).rank ∧
      Set.ncard (Function.support w) ≤ Fintype.card n ∧
      b ≤ (Set.ncard (Function.support w)).factorial * H ^ Set.ncard (Function.support w) ∧
      (∀ j : k, p j ≤
        (Set.ncard (Function.support w)).factorial * H ^ Set.ncard (Function.support w)) ∧
      b ≤ (Fintype.card n).factorial * (max 1 H) ^ Fintype.card n ∧
      (∀ j : k, p j ≤ (Fintype.card n).factorial * (max 1 H) ^ Fintype.card n) := by
  let A0 : Matrix (Fin 0) n ℚ := Matrix.of Fin.elim0
  have himp : RationalFarkas.RealImplies A0 (castIntVec c) (castIntMatrix D) := by
    intro x _ hx_cone
    rw [← heqR]
    have hdot : (RationalOrbit.castMatrix (castIntMatrix D) *ᵥ wR) ⬝ᵥ x =
        wR ⬝ᵥ ((RationalOrbit.castMatrix (castIntMatrix D))ᵀ *ᵥ x) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hdot]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hwR j) (hx_cone j)
  obtain ⟨y₀, w₀, _, hw₀, heq₀, _, _, _⟩ :=
    RationalFarkas.exists_sparse_implication_certificate A0 (castIntVec c) (castIntMatrix D) himp
  have heq_cone : castIntMatrix D *ᵥ w₀ = castIntVec c := by
    have hAy : A0ᵀ *ᵥ y₀ = 0 := by
      funext i
      simp [Matrix.mulVec, dotProduct]
    rw [hAy, add_zero] at heq₀
    exact heq₀.symm
  obtain ⟨b, p, w, hb_pos, hw_eq, hw, heq, hint_eq, _, hncard_rk, hncard_n,
    hb_r, hp_r, hb_n, hp_n⟩ :=
    exists_bounded_cone_certificate D c H hD hc w₀ hw₀ heq_cone
  exact ⟨b, p, w, hb_pos, hw_eq, hw, heq, hint_eq, hncard_rk, hncard_n,
    hb_r, hp_r, hb_n, hp_n⟩

end IntegralConeHeight

section FreeEqualityMultipliers

variable {m n k : Type*}

/-- Put the columns of `D`, `Aᵀ`, and `-Aᵀ` into one integer matrix. -/
def augMatrix (A : Matrix m n ℤ) (D : Matrix n k ℤ) : Matrix n (k ⊕ (m ⊕ m)) ℤ :=
  fun i u =>
    match u with
    | Sum.inl j => D i j
    | Sum.inr (Sum.inl a) => A a i
    | Sum.inr (Sum.inr a) => -A a i

private lemma augMatrix_abs_le (A : Matrix m n ℤ) (D : Matrix n k ℤ) (H : ℕ)
    (hA : ∀ a i, |A a i| ≤ (H : ℤ))
    (hD : ∀ i j, |D i j| ≤ (H : ℤ)) :
    ∀ i u, |augMatrix A D i u| ≤ (H : ℤ) := by
  intro i u
  rcases u with j | (a | a)
  · exact hD i j
  · exact hA a i
  · simpa [augMatrix, abs_neg] using hA a i

private lemma castIntMatrix_augMatrix_mulVec [Fintype m] [Fintype k]
    (A : Matrix m n ℤ) (D : Matrix n k ℤ) (W : k ⊕ (m ⊕ m) → ℚ) :
    castIntMatrix (augMatrix A D) *ᵥ W =
      castIntMatrix D *ᵥ (fun j => W (Sum.inl j)) +
        (castIntMatrix A)ᵀ *ᵥ (fun a => W (Sum.inr (Sum.inl a)) - W (Sum.inr (Sum.inr a))) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Fintype.sum_sum_type,
    castIntMatrix, augMatrix, Matrix.map_apply, Matrix.transpose_apply, Int.cast_neg]
  have hdiff :
      ∑ a : m, (A a i : ℚ) * (W (Sum.inr (Sum.inl a)) - W (Sum.inr (Sum.inr a))) =
        ∑ a : m, (A a i : ℚ) * W (Sum.inr (Sum.inl a)) +
          ∑ a : m, -(A a i : ℚ) * W (Sum.inr (Sum.inr a)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [hdiff]

private lemma rank_castIntMatrix_augMatrix_le [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℤ) (D : Matrix n k ℤ) :
    (castIntMatrix (augMatrix A D)).rank ≤
      (OrbitSparsity.stackedMatrix (castIntMatrix A) (castIntMatrix D)).rank := by
  let Aq := castIntMatrix A
  let Dq := castIntMatrix D
  have hrange_le :
      LinearMap.range (castIntMatrix (augMatrix A D)).mulVecLin ≤
        LinearMap.range (OrbitSparsity.stackedMatrix Aq Dq)ᵀ.mulVecLin := by
    rintro v ⟨W, rfl⟩
    refine ⟨Sum.elim (fun a => W (Sum.inr (Sum.inl a)) - W (Sum.inr (Sum.inr a)))
      (fun j => W (Sum.inl j)), ?_⟩
    change (OrbitSparsity.stackedMatrix Aq Dq)ᵀ *ᵥ
      Sum.elim (fun a => W (Sum.inr (Sum.inl a)) - W (Sum.inr (Sum.inr a)))
        (fun j => W (Sum.inl j)) = castIntMatrix (augMatrix A D) *ᵥ W
    rw [castIntMatrix_augMatrix_mulVec]
    funext i
    simp only [OrbitSparsity.stackedMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.add_apply,
      Aq, Dq]
    ring
  have hfin := Submodule.finrank_mono hrange_le
  change (castIntMatrix (augMatrix A D)).rank ≤ (OrbitSparsity.stackedMatrix Aq Dq)ᵀ.rank at hfin
  rwa [Matrix.rank_transpose] at hfin

/-- A rational implication witness gives a sparse certificate with one positive denominator.
The denominator and the absolute numerators are at most `r! * H^r` for support size `r`. -/
theorem exists_bounded_implication_certificate_of_witness
    [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℤ) (c : n → ℤ) (D : Matrix n k ℤ) (H : ℕ)
    (hA : ∀ a i, |A a i| ≤ (H : ℤ))
    (hc : ∀ i, |c i| ≤ (H : ℤ))
    (hD : ∀ i j, |D i j| ≤ (H : ℤ))
    (y₀ : m → ℚ) (w₀ : k → ℚ)
    (hw₀ : ∀ j : k, 0 ≤ w₀ j)
    (heq₀ : castIntVec c + (castIntMatrix A)ᵀ *ᵥ y₀ = castIntMatrix D *ᵥ w₀) :
    ∃ (b : ℕ) (q : m → ℤ) (p : k → ℕ) (y : m → ℚ) (w : k → ℚ),
      0 < b ∧
      (∀ a : m, y a = (q a : ℚ) / (b : ℚ)) ∧
      (∀ j : k, w j = (p j : ℚ) / (b : ℚ)) ∧
      RationalFarkas.checkImplication (castIntMatrix A) (castIntVec c) (castIntMatrix D) y w = true ∧
      (∀ j : k, 0 ≤ w j) ∧
      castIntVec c + (castIntMatrix A)ᵀ *ᵥ y = castIntMatrix D *ᵥ w ∧
      (b : ℤ) • c + Aᵀ *ᵥ q = D *ᵥ (fun j => (p j : ℤ)) ∧
      Function.support w ⊆ Function.support w₀ ∧
      Set.ncard (Function.support w) ≤
        (OrbitSparsity.stackedMatrix (castIntMatrix A) (castIntMatrix D)).rank -
          (castIntMatrix A).rank ∧
      Set.ncard (Function.support w) ≤ (castIntMatrix D).rank ∧
      Set.ncard (Function.support y) + Set.ncard (Function.support w) ≤
        (OrbitSparsity.stackedMatrix (castIntMatrix A) (castIntMatrix D)).rank ∧
      Set.ncard (Function.support y) + Set.ncard (Function.support w) ≤ Fintype.card n ∧
      b ≤ (Set.ncard (Function.support y) + Set.ncard (Function.support w)).factorial *
        H ^ (Set.ncard (Function.support y) + Set.ncard (Function.support w)) ∧
      (∀ a : m, (q a).natAbs ≤
        (Set.ncard (Function.support y) + Set.ncard (Function.support w)).factorial *
          H ^ (Set.ncard (Function.support y) + Set.ncard (Function.support w))) ∧
      (∀ j : k, p j ≤
        (Set.ncard (Function.support y) + Set.ncard (Function.support w)).factorial *
          H ^ (Set.ncard (Function.support y) + Set.ncard (Function.support w))) ∧
      b ≤ (Fintype.card n).factorial * (max 1 H) ^ Fintype.card n ∧
      (∀ a : m, (q a).natAbs ≤ (Fintype.card n).factorial * (max 1 H) ^ Fintype.card n) ∧
      (∀ j : k, p j ≤ (Fintype.card n).factorial * (max 1 H) ^ Fintype.card n) := by
  classical
  obtain ⟨y₁, w₁, hw₁, heq₁, hsupp_w₁, hcard_w₁⟩ :=
    RationalFarkas.prune_primal_support
      (castIntMatrix A) (castIntVec c) (castIntMatrix D) y₀ w₀ hw₀ heq₀
  let W₁ : k ⊕ (m ⊕ m) → ℚ := fun u =>
    match u with
    | Sum.inl j => w₁ j
    | Sum.inr (Sum.inl a) => max (-y₁ a) 0
    | Sum.inr (Sum.inr a) => max (y₁ a) 0
  have hW₁_nn : ∀ u, 0 ≤ W₁ u := by
    intro u
    rcases u with j | (a | a)
    · exact hw₁ j
    · exact le_max_right _ _
    · exact le_max_right _ _
  have hW₁_eq : castIntMatrix (augMatrix A D) *ᵥ W₁ = castIntVec c := by
    rw [castIntMatrix_augMatrix_mulVec]
    have hdiff : (fun a => W₁ (Sum.inr (Sum.inl a)) - W₁ (Sum.inr (Sum.inr a))) = -y₁ := by
      funext a
      dsimp only [W₁, Pi.neg_apply]
      rcases le_total (y₁ a) 0 with hle | hge
      · have hneg : 0 ≤ -y₁ a := neg_nonneg.mpr hle
        rw [max_eq_left hneg, max_eq_right hle, sub_zero]
      · have hneg : -y₁ a ≤ 0 := neg_nonpos.mpr hge
        rw [max_eq_right hneg, max_eq_left hge, zero_sub]
    rw [hdiff, Matrix.mulVec_neg]
    have hsub : castIntMatrix D *ᵥ w₁ - (castIntMatrix A)ᵀ *ᵥ y₁ = castIntVec c := by
      rw [← heq₁]
      abel
    simpa [W₁, sub_eq_add_neg] using hsub
  obtain ⟨b, P, W, hb_pos, hW_eq, hW_nn, hW_mul, _, hW_supp, hW_li, hW_rk, _, hb_r, hP_r, _, _⟩ :=
    exists_bounded_cone_certificate_linearIndependent
      (augMatrix A D) c H (augMatrix_abs_le A D H hA hD) hc W₁ hW₁_nn hW₁_eq
  let p : k → ℕ := fun j => P (Sum.inl j)
  let w : k → ℚ := fun j => W (Sum.inl j)
  let q : m → ℤ := fun a => (P (Sum.inr (Sum.inr a)) : ℤ) - (P (Sum.inr (Sum.inl a)) : ℤ)
  let y : m → ℚ := fun a => W (Sum.inr (Sum.inr a)) - W (Sum.inr (Sum.inl a))
  have hdisj : ∀ a : m,
      ¬ (Sum.inr (Sum.inl a) ∈ Function.support W ∧ Sum.inr (Sum.inr a) ∈ Function.support W) := by
    rintro a ⟨h1, h2⟩
    let u₁ : Function.support W := ⟨Sum.inr (Sum.inl a), h1⟩
    let u₂ : Function.support W := ⟨Sum.inr (Sum.inr a), h2⟩
    have hne : u₁ ≠ u₂ := by
      intro h
      have hv := congrArg Subtype.val h
      simp [u₁, u₂] at hv
    let g : Function.support W → ℚ := fun u => if u = u₁ ∨ u = u₂ then 1 else 0
    have hsum : ∑ u : Function.support W,
        g u • (fun i : n => castIntMatrix (augMatrix A D) i u.1) = 0 := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hpair : ∑ u : Function.support W,
          g u * castIntMatrix (augMatrix A D) i u.1 =
          ∑ u ∈ ({u₁, u₂} : Finset (Function.support W)),
            g u * castIntMatrix (augMatrix A D) i u.1 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro u _ hu_not
        have hnot1 : u ≠ u₁ := fun h => hu_not (by simp [h])
        have hnot2 : u ≠ u₂ := fun h => hu_not (by simp [h])
        simp [g, hnot1, hnot2]
      rw [hpair, Finset.sum_pair hne]
      simp [g, u₁, u₂, castIntMatrix, augMatrix]
    have hg0 := Fintype.linearIndependent_iff.mp hW_li g hsum u₁
    simp [g] at hg0
  have hP_zero_or : ∀ a : m, P (Sum.inr (Sum.inl a)) = 0 ∨ P (Sum.inr (Sum.inr a)) = 0 := by
    intro a
    by_cases h1 : Sum.inr (Sum.inl a) ∈ Function.support W
    · right
      have h2 : Sum.inr (Sum.inr a) ∉ Function.support W := fun h2 => hdisj a ⟨h1, h2⟩
      have hW0 : W (Sum.inr (Sum.inr a)) = 0 := by simpa [Function.mem_support] using h2
      have hfrac : (P (Sum.inr (Sum.inr a)) : ℚ) / (b : ℚ) = 0 := by
        rw [← hW_eq]; exact hW0
      have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
      have hPQ : (P (Sum.inr (Sum.inr a)) : ℚ) = 0 := (div_eq_zero_iff.mp hfrac).resolve_right hbQ
      exact Nat.cast_eq_zero.mp hPQ
    · left
      have hW0 : W (Sum.inr (Sum.inl a)) = 0 := by simpa [Function.mem_support] using h1
      have hfrac : (P (Sum.inr (Sum.inl a)) : ℚ) / (b : ℚ) = 0 := by
        rw [← hW_eq]; exact hW0
      have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
      have hPQ : (P (Sum.inr (Sum.inl a)) : ℚ) = 0 := (div_eq_zero_iff.mp hfrac).resolve_right hbQ
      exact Nat.cast_eq_zero.mp hPQ
  have hy_eq : ∀ a : m, y a = (q a : ℚ) / (b : ℚ) := by
    intro a
    simp only [y, q, hW_eq, Int.cast_sub, Int.cast_natCast, sub_div]
  have hw_eq : ∀ j : k, w j = (p j : ℚ) / (b : ℚ) := fun j => hW_eq (Sum.inl j)
  have hw_nn : ∀ j : k, 0 ≤ w j := fun j => hW_nn (Sum.inl j)
  have heq : castIntVec c + (castIntMatrix A)ᵀ *ᵥ y = castIntMatrix D *ᵥ w := by
    rw [castIntMatrix_augMatrix_mulVec] at hW_mul
    have hy_neg : (fun a => W (Sum.inr (Sum.inl a)) - W (Sum.inr (Sum.inr a))) = -y := by
      funext a
      simp [y]
    rw [hy_neg, Matrix.mulVec_neg] at hW_mul
    rw [← hW_mul]
    abel
  have hcert : RationalFarkas.checkImplication
      (castIntMatrix A) (castIntVec c) (castIntMatrix D) y w = true :=
    (RationalFarkas.checkImplication_eq_true_iff _ _ _ y w).mpr ⟨hw_nn, heq⟩
  have hint_eq : (b : ℤ) • c + Aᵀ *ᵥ q = D *ᵥ (fun j => (p j : ℤ)) := by
    funext i
    have hq_i : (((b : ℤ) • c + Aᵀ *ᵥ q) i : ℚ) = ((D *ᵥ (fun j => (p j : ℤ))) i : ℚ) := by
      have hi := congrFun heq i
      have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
      have hmul : (castIntVec c + (castIntMatrix A)ᵀ *ᵥ y) i * (b : ℚ) =
          (castIntMatrix D *ᵥ w) i * (b : ℚ) := by rw [hi]
      have hlhs : (castIntVec c + (castIntMatrix A)ᵀ *ᵥ y) i * (b : ℚ) =
          (((b : ℤ) • c + Aᵀ *ᵥ q) i : ℚ) := by
        simp only [Pi.add_apply, add_mul, Matrix.mulVec, dotProduct, castIntMatrix, castIntVec,
          Matrix.map_apply, Matrix.transpose_apply, Finset.sum_mul, Int.cast_add, Int.cast_sum,
          Int.cast_mul, Int.cast_natCast, Pi.smul_apply, smul_eq_mul]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun a _ => ?_
          rw [hy_eq a, mul_assoc, div_mul_cancel₀ _ hbQ]
      have hrhs : (castIntMatrix D *ᵥ w) i * (b : ℚ) =
          ((D *ᵥ (fun j => (p j : ℤ))) i : ℚ) := by
        simp only [Matrix.mulVec, dotProduct, castIntMatrix, Matrix.map_apply,
          Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hw_eq j, mul_assoc, div_mul_cancel₀ _ hbQ]
      rw [← hlhs, ← hrhs, hmul]
    exact Int.cast_injective hq_i
  have hsupp_w_sub_w₁ : Function.support w ⊆ Function.support w₁ := by
    intro j hj
    have hmem : Sum.inl j ∈ Function.support W := hj
    exact hW_supp hmem
  have hsupp_w_sub : Function.support w ⊆ Function.support w₀ :=
    hsupp_w_sub_w₁.trans hsupp_w₁
  have hncard_w_proj : Set.ncard (Function.support w) ≤
      (OrbitSparsity.stackedMatrix (castIntMatrix A) (castIntMatrix D)).rank -
        (castIntMatrix A).rank :=
    (Set.ncard_le_ncard hsupp_w_sub_w₁ (Set.toFinite _)).trans hcard_w₁
  have hncard_w_rk : Set.ncard (Function.support w) ≤ (castIntMatrix D).rank :=
    hncard_w_proj.trans (RationalFarkas.projected_rank_le_rank _ _)
  have hsupp_card_eq :
      Set.ncard (Function.support y) + Set.ncard (Function.support w) =
        Set.ncard (Function.support W) := by
    have hcard_y : Set.ncard (Function.support y) = (Finset.univ.filter fun a : m => y a ≠ 0).card := by
      have hset : Function.support y = ↑(Finset.univ.filter fun a : m => y a ≠ 0) := by
        ext a; simp [Function.mem_support]
      rw [hset, Set.ncard_coe_Finset]
    have hcard_w : Set.ncard (Function.support w) = (Finset.univ.filter fun j : k => w j ≠ 0).card := by
      have hset : Function.support w = ↑(Finset.univ.filter fun j : k => w j ≠ 0) := by
        ext j; simp [Function.mem_support]
      rw [hset, Set.ncard_coe_Finset]
    have hcard_W : Set.ncard (Function.support W) =
        (Finset.univ.filter fun u : k ⊕ (m ⊕ m) => W u ≠ 0).card := by
      have hset : Function.support W = ↑(Finset.univ.filter fun u : k ⊕ (m ⊕ m) => W u ≠ 0) := by
        ext u; simp [Function.mem_support]
      rw [hset, Set.ncard_coe_Finset]
    rw [hcard_y, hcard_w, hcard_W]
    let Sw := Finset.univ.filter fun j : k => w j ≠ 0
    let S1 := Finset.univ.filter fun a : m => W (Sum.inr (Sum.inl a)) ≠ 0
    let S2 := Finset.univ.filter fun a : m => W (Sum.inr (Sum.inr a)) ≠ 0
    let Sy := Finset.univ.filter fun a : m => y a ≠ 0
    have hS12_disj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      exact hdisj a ⟨(Finset.mem_filter.mp ha1).2, (Finset.mem_filter.mp ha2).2⟩
    have hSy_eq : Sy = S1 ∪ S2 := by
      ext a
      simp only [Sy, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, y]
      constructor
      · intro hne
        by_contra hboth
        push_neg at hboth
        rcases hboth with ⟨h1, h2⟩
        apply hne
        simp [h1, h2]
      · rintro (h1 | h2)
        · have h2 : W (Sum.inr (Sum.inr a)) = 0 := by
            by_contra h2'
            exact hdisj a ⟨h1, h2'⟩
          simp [h2, h1]
        · have h1 : W (Sum.inr (Sum.inl a)) = 0 := by
            by_contra h1'
            exact hdisj a ⟨h1', h2⟩
          simp [h1, h2]
    have hSW_card : (Finset.univ.filter fun u : k ⊕ (m ⊕ m) => W u ≠ 0).card =
        Sw.card + (S1.card + S2.card) := by
      have h1 : (Finset.univ.filter fun u : k ⊕ (m ⊕ m) => W u ≠ 0) =
          Sw.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
            (S1.map ⟨fun a => Sum.inr (Sum.inl a), fun _ _ h => by simpa using h⟩ ∪
              S2.map ⟨fun a => Sum.inr (Sum.inr a), fun _ _ h => by simpa using h⟩) := by
        ext u
        rcases u with j | (a | a) <;> simp [Sw, S1, S2, w]
      rw [h1, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
      · simp
      · rw [Finset.disjoint_left]
        intro u hu1 hu2
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hu1 hu2
        rcases hu1 with ⟨a1, _, rfl⟩
        rcases hu2 with ⟨a2, _, h⟩
        simp at h
      · rw [Finset.disjoint_left]
        intro u hu1 hu2
        simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk] at hu1 hu2
        rcases hu1 with ⟨j, _, rfl⟩
        rcases hu2 with ⟨a, _, h⟩ | ⟨a, _, h⟩ <;> simp at h
    have hSy_card : Sy.card = S1.card + S2.card := by
      rw [hSy_eq, Finset.card_union_of_disjoint hS12_disj]
    change Sy.card + Sw.card = (Finset.univ.filter fun u : k ⊕ (m ⊕ m) => W u ≠ 0).card
    omega
  have hsum_stack :
      Set.ncard (Function.support y) + Set.ncard (Function.support w) ≤
        (OrbitSparsity.stackedMatrix (castIntMatrix A) (castIntMatrix D)).rank := by
    rw [hsupp_card_eq]
    exact hW_rk.trans (rank_castIntMatrix_augMatrix_le A D)
  have hsum_n : Set.ncard (Function.support y) + Set.ncard (Function.support w) ≤ Fintype.card n :=
    hsum_stack.trans (Matrix.rank_le_card_width _)
  have hb_r' : b ≤
      (Set.ncard (Function.support y) + Set.ncard (Function.support w)).factorial *
        H ^ (Set.ncard (Function.support y) + Set.ncard (Function.support w)) := by
    rw [hsupp_card_eq]
    exact hb_r
  have hq_r' : ∀ a : m, (q a).natAbs ≤
      (Set.ncard (Function.support y) + Set.ncard (Function.support w)).factorial *
        H ^ (Set.ncard (Function.support y) + Set.ncard (Function.support w)) := by
    intro a
    rw [hsupp_card_eq]
    rcases hP_zero_or a with h1 | h2
    · have hqa : (q a).natAbs = P (Sum.inr (Sum.inr a)) := by
        simp [q, h1]
      rw [hqa]
      exact hP_r (Sum.inr (Sum.inr a))
    · have hqa : (q a).natAbs = P (Sum.inr (Sum.inl a)) := by
        simp [q, h2]
      rw [hqa]
      exact hP_r (Sum.inr (Sum.inl a))
  have hp_r' : ∀ j : k, p j ≤
      (Set.ncard (Function.support y) + Set.ncard (Function.support w)).factorial *
        H ^ (Set.ncard (Function.support y) + Set.ncard (Function.support w)) := by
    intro j
    rw [hsupp_card_eq]
    exact hP_r (Sum.inl j)
  have hmono :
      (Set.ncard (Function.support y) + Set.ncard (Function.support w)).factorial *
        H ^ (Set.ncard (Function.support y) + Set.ncard (Function.support w)) ≤
        (Fintype.card n).factorial * (max 1 H) ^ Fintype.card n :=
    factorial_mul_pow_le _ _ H hsum_n
  exact ⟨b, q, p, y, w, hb_pos, hy_eq, hw_eq, hcert, hw_nn, heq, hint_eq,
    hsupp_w_sub, hncard_w_proj, hncard_w_rk, hsum_stack, hsum_n,
    hb_r', hq_r', hp_r',
    hb_r'.trans hmono, fun a => (hq_r' a).trans hmono, fun j => (hp_r' j).trans hmono⟩

/-- A valid linear implication on integer data gives a sparse rational witness.
The denominator and the absolute numerators are at most `n! * (max 1 H)^n`. -/
theorem exists_bounded_implication_certificate
    [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℤ) (c : n → ℤ) (D : Matrix n k ℤ) (H : ℕ)
    (hA : ∀ a i, |A a i| ≤ (H : ℤ))
    (hc : ∀ i, |c i| ≤ (H : ℤ))
    (hD : ∀ i j, |D i j| ≤ (H : ℤ))
    (himp : RationalFarkas.RealImplies (castIntMatrix A) (castIntVec c) (castIntMatrix D)) :
    ∃ (b : ℕ) (q : m → ℤ) (p : k → ℕ) (y : m → ℚ) (w : k → ℚ),
      0 < b ∧
      (∀ a : m, y a = (q a : ℚ) / (b : ℚ)) ∧
      (∀ j : k, w j = (p j : ℚ) / (b : ℚ)) ∧
      RationalFarkas.checkImplication (castIntMatrix A) (castIntVec c) (castIntMatrix D) y w = true ∧
      (∀ j : k, 0 ≤ w j) ∧
      castIntVec c + (castIntMatrix A)ᵀ *ᵥ y = castIntMatrix D *ᵥ w ∧
      (b : ℤ) • c + Aᵀ *ᵥ q = D *ᵥ (fun j => (p j : ℤ)) ∧
      Set.ncard (Function.support w) ≤
        (OrbitSparsity.stackedMatrix (castIntMatrix A) (castIntMatrix D)).rank -
          (castIntMatrix A).rank ∧
      Set.ncard (Function.support w) ≤ (castIntMatrix D).rank ∧
      Set.ncard (Function.support y) + Set.ncard (Function.support w) ≤
        (OrbitSparsity.stackedMatrix (castIntMatrix A) (castIntMatrix D)).rank ∧
      Set.ncard (Function.support y) + Set.ncard (Function.support w) ≤ Fintype.card n ∧
      b ≤ (Set.ncard (Function.support y) + Set.ncard (Function.support w)).factorial *
        H ^ (Set.ncard (Function.support y) + Set.ncard (Function.support w)) ∧
      (∀ a : m, (q a).natAbs ≤
        (Set.ncard (Function.support y) + Set.ncard (Function.support w)).factorial *
          H ^ (Set.ncard (Function.support y) + Set.ncard (Function.support w))) ∧
      (∀ j : k, p j ≤
        (Set.ncard (Function.support y) + Set.ncard (Function.support w)).factorial *
          H ^ (Set.ncard (Function.support y) + Set.ncard (Function.support w))) ∧
      b ≤ (Fintype.card n).factorial * (max 1 H) ^ Fintype.card n ∧
      (∀ a : m, (q a).natAbs ≤ (Fintype.card n).factorial * (max 1 H) ^ Fintype.card n) ∧
      (∀ j : k, p j ≤ (Fintype.card n).factorial * (max 1 H) ^ Fintype.card n) := by
  obtain ⟨y₀, w₀, _, hw₀, heq₀, _, _, _⟩ :=
    RationalFarkas.exists_sparse_implication_certificate
      (castIntMatrix A) (castIntVec c) (castIntMatrix D) himp
  obtain ⟨b, q, p, y, w, hb_pos, hy_eq, hw_eq, hcert, hw_nn, heq, hint_eq,
    _, hncard_w_proj, hncard_w_rk, hsum_stack, hsum_n,
    hb_r, hq_r, hp_r, hb_n, hq_n, hp_n⟩ :=
    exists_bounded_implication_certificate_of_witness A c D H hA hc hD y₀ w₀ hw₀ heq₀
  exact ⟨b, q, p, y, w, hb_pos, hy_eq, hw_eq, hcert, hw_nn, heq, hint_eq,
    hncard_w_proj, hncard_w_rk, hsum_stack, hsum_n,
    hb_r, hq_r, hp_r, hb_n, hq_n, hp_n⟩

/-- For bounded integer data, a real linear implication holds if and only if a bounded sparse certificate exists.
The certificate needs only one positive denominator. -/
theorem realImplies_iff_bounded_implication_certificate
    [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℤ) (c : n → ℤ) (D : Matrix n k ℤ) (H : ℕ)
    (hA : ∀ a i, |A a i| ≤ (H : ℤ))
    (hc : ∀ i, |c i| ≤ (H : ℤ))
    (hD : ∀ i j, |D i j| ≤ (H : ℤ)) :
    RationalFarkas.RealImplies (castIntMatrix A) (castIntVec c) (castIntMatrix D) ↔
      ∃ (b : ℕ) (q : m → ℤ) (p : k → ℕ) (y : m → ℚ) (w : k → ℚ),
        0 < b ∧
        (∀ a : m, y a = (q a : ℚ) / (b : ℚ)) ∧
        (∀ j : k, w j = (p j : ℚ) / (b : ℚ)) ∧
        RationalFarkas.checkImplication
          (castIntMatrix A) (castIntVec c) (castIntMatrix D) y w = true ∧
        Set.ncard (Function.support y) + Set.ncard (Function.support w) ≤ Fintype.card n ∧
        b ≤ (Fintype.card n).factorial * (max 1 H) ^ Fintype.card n ∧
        (∀ a : m, (q a).natAbs ≤ (Fintype.card n).factorial * (max 1 H) ^ Fintype.card n) ∧
        (∀ j : k, p j ≤ (Fintype.card n).factorial * (max 1 H) ^ Fintype.card n) := by
  constructor
  · intro himp
    obtain ⟨b, q, p, y, w, hb_pos, hy_eq, hw_eq, hcert, _, _, _, _, _, _, hsum_n,
      _, _, _, hb_n, hq_n, hp_n⟩ :=
      exists_bounded_implication_certificate A c D H hA hc hD himp
    exact ⟨b, q, p, y, w, hb_pos, hy_eq, hw_eq, hcert, hsum_n, hb_n, hq_n, hp_n⟩
  · rintro ⟨_, _, _, y, w, _, _, _, hcert, _, _, _, _⟩
    exact RationalFarkas.checkImplication_sound _ _ _ y w hcert

end FreeEqualityMultipliers

end FarkasHeight

#print axioms FarkasHeight.factorial_mul_pow_le
#print axioms FarkasHeight.abs_det_le_factorial_mul_pow
#print axioms FarkasHeight.natAbs_det_le_factorial_mul_pow
#print axioms FarkasHeight.abs_cramer_le_factorial_mul_pow
#print axioms FarkasHeight.natAbs_cramer_le_factorial_mul_pow
#print axioms FarkasHeight.prune_cone_linearIndependent
#print axioms FarkasHeight.exists_nonsingular_row_submatrix
#print axioms FarkasHeight.ncard_support_le_rank
#print axioms FarkasHeight.bounded_weights_of_linearIndependent
#print axioms FarkasHeight.exists_bounded_cone_certificate_linearIndependent
#print axioms FarkasHeight.exists_bounded_cone_certificate
#print axioms FarkasHeight.exists_bounded_cone_certificate_of_real_witness
#print axioms FarkasHeight.exists_bounded_implication_certificate_of_witness
#print axioms FarkasHeight.exists_bounded_implication_certificate
#print axioms FarkasHeight.realImplies_iff_bounded_implication_certificate
