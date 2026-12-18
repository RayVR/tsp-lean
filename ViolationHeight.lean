import FarkasHeight

open scoped BigOperators Matrix

namespace ViolationHeight

section SingleEntryCramerBounds

variable {ι : Type*}

private lemma card_perm_apply_eq [Fintype ι] [DecidableEq ι] (j i₀ : ι) :
    (Finset.univ.filter fun σ : Equiv.Perm ι => σ j = i₀).card =
      (Fintype.card ι - 1).factorial := by
  have h1 : (Finset.univ.filter fun σ : Equiv.Perm ι => σ j = i₀).card =
      Fintype.card {σ : Equiv.Perm ι // σ j = i₀} := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun σ => by simp)
  have hcard_ne : Fintype.card {t : ι // t ≠ j} = Fintype.card ι - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have h : {σ : Equiv.Perm ι // σ j = i₀} ≃ Equiv.Perm {t : ι // t ≠ j} :=
    (Equiv.subtypeEquiv (Equiv.mulLeft (Equiv.swap i₀ j)) (by
      intro σ
      change σ j = i₀ ↔ ∀ a : ι, ¬(a ≠ j) → Equiv.swap i₀ j (σ a) = a
      simp only [not_not,forall_eq]
      constructor
      · intro he
        rw [he,Equiv.swap_apply_left]
      · intro he
        simpa using congrArg (Equiv.swap i₀ j) he)).trans
      (Equiv.Perm.subtypeEquivSubtypePerm (fun t => t ≠ j)).symm
  rw [h1, Fintype.card_congr h, Fintype.card_perm, hcard_ne]

/-- For `1 ≤ H`, the bound `r! * H^r` increases weakly with the rank. -/
theorem factorial_mul_pow_le_of_pos (r n H : ℕ) (hr : r ≤ n) (hH : 1 ≤ H) :
    r.factorial * H ^ r ≤ n.factorial * H ^ n := by
  have hmax : max 1 H = H := max_eq_right hH
  simpa [hmax] using FarkasHeight.factorial_mul_pow_le r n H hr

/-- The absolute value of each Cramer numerator is at most `(n - 1)! * H^(n - 1)`.
The right side has one possible nonzero entry of absolute value at most one. -/
theorem abs_cramer_single_le_factorial_mul_pow [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (v : ι → ℤ) (i₀ : ι) (H : ℤ)
    (hM : ∀ i j : ι, |M i j| ≤ H)
    (hv₀ : |v i₀| ≤ 1)
    (hv_off : ∀ i : ι, i ≠ i₀ → v i = 0)
    (j : ι) :
    |M.cramer v j| ≤ ((Fintype.card ι - 1).factorial : ℤ) * H ^ (Fintype.card ι - 1) := by
  rw [Matrix.cramer_apply, Matrix.det_apply']
  let F : Finset (Equiv.Perm ι) := Finset.univ.filter fun σ : Equiv.Perm ι => σ j = i₀
  have hsum_eq :
      ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℤ) * ∏ t : ι, (M.updateCol j v) (σ t) t =
        ∑ σ ∈ F, (Equiv.Perm.sign σ : ℤ) * ∏ t : ι, (M.updateCol j v) (σ t) t := by
    symm
    refine Finset.sum_subset (Finset.subset_univ F) fun σ _ hnot => ?_
    have hne : σ j ≠ i₀ := by simpa [F] using hnot
    have hzero : (M.updateCol j v) (σ j) j = 0 := by
      simp [Matrix.updateCol_self, hv_off (σ j) hne]
    have hprod0 : ∏ t : ι, (M.updateCol j v) (σ t) t = 0 :=
      Finset.prod_eq_zero (f := fun t => (M.updateCol j v) (σ t) t) (Finset.mem_univ j) hzero
    rw [hprod0, mul_zero]
  change |∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℤ) * ∏ t : ι, (M.updateCol j v) (σ t) t| ≤ _
  rw [hsum_eq]
  calc
    |∑ σ ∈ F, (Equiv.Perm.sign σ : ℤ) * ∏ t : ι, (M.updateCol j v) (σ t) t|
        ≤ ∑ σ ∈ F, |(Equiv.Perm.sign σ : ℤ) * ∏ t : ι, (M.updateCol j v) (σ t) t| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ ∈ F, H ^ (Fintype.card ι - 1) := by
      refine Finset.sum_le_sum fun σ hσ => ?_
      have hσj : σ j = i₀ := (Finset.mem_filter.mp hσ).2
      have hsign : |(Equiv.Perm.sign σ : ℤ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hneg1
        · simp [h1]
        · simp [hneg1]
      rw [abs_mul, hsign, one_mul, Finset.abs_prod,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have hcolj : |(M.updateCol j v) (σ j) j| ≤ 1 := by
        simpa [Matrix.updateCol_self, hσj] using hv₀
      have hprod_nn : 0 ≤ ∏ t ∈ Finset.univ.erase j, |(M.updateCol j v) (σ t) t| :=
        Finset.prod_nonneg fun _ _ => abs_nonneg _
      calc
        |(M.updateCol j v) (σ j) j| * ∏ t ∈ Finset.univ.erase j, |(M.updateCol j v) (σ t) t|
            ≤ 1 * ∏ t ∈ Finset.univ.erase j, |(M.updateCol j v) (σ t) t| :=
          mul_le_mul_of_nonneg_right hcolj hprod_nn
        _ = ∏ t ∈ Finset.univ.erase j, |(M.updateCol j v) (σ t) t| := one_mul _
        _ ≤ ∏ _t ∈ Finset.univ.erase j, H := by
          refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun t ht => ?_
          have hne : t ≠ j := (Finset.mem_erase.mp ht).1
          simpa [Matrix.updateCol_ne hne] using hM (σ t) t
        _ = H ^ (Fintype.card ι - 1) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ]
    _ = ((Fintype.card ι - 1).factorial : ℤ) * H ^ (Fintype.card ι - 1) := by
      rw [Finset.sum_const, nsmul_eq_mul, card_perm_apply_eq]

/-- The same Cramer bound holds for the natural absolute value. -/
theorem natAbs_cramer_single_le_factorial_mul_pow [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (v : ι → ℤ) (i₀ : ι) (H : ℕ)
    (hM : ∀ i j : ι, |M i j| ≤ (H : ℤ))
    (hv₀ : |v i₀| ≤ 1)
    (hv_off : ∀ i : ι, i ≠ i₀ → v i = 0)
    (j : ι) :
    (M.cramer v j).natAbs ≤ (Fintype.card ι - 1).factorial * H ^ (Fintype.card ι - 1) := by
  have habs := abs_cramer_single_le_factorial_mul_pow M v i₀ (H : ℤ) hM hv₀ hv_off j
  have hcast : (((M.cramer v j).natAbs : ℕ) : ℤ) ≤
      ((((Fintype.card ι - 1).factorial * H ^ (Fintype.card ι - 1) : ℕ) : ℤ)) := by
    simpa [Int.natCast_natAbs] using habs
  exact Int.ofNat_le.mp hcast

end SingleEntryCramerBounds

section IntegralViolationHeight

variable {m n k : Type*}

private lemma det_castIntMatrix [Fintype n] [DecidableEq n] (M : Matrix n n ℤ) :
    (FarkasHeight.castIntMatrix M).det = (M.det : ℚ) := by
  change (M.map (Int.castRingHom ℚ)).det = (M.det : ℚ)
  simpa using ((Int.castRingHom ℚ).map_det M).symm

private lemma cramer_castIntMatrix [Fintype n] [DecidableEq n]
    (M : Matrix n n ℤ) (v : n → ℤ) (j : n) :
    (FarkasHeight.castIntMatrix M).cramer (FarkasHeight.castIntVec v) j = (M.cramer v j : ℚ) := by
  rw [Matrix.cramer_apply, Matrix.cramer_apply]
  have hupd : (FarkasHeight.castIntMatrix M).updateCol j (FarkasHeight.castIntVec v) =
      FarkasHeight.castIntMatrix (M.updateCol j v) := by
    ext i l
    by_cases hl : l = j
    · subst hl
      simp [FarkasHeight.castIntMatrix, FarkasHeight.castIntVec]
    · simp [FarkasHeight.castIntMatrix, Matrix.updateCol_ne hl]
  rw [hupd, det_castIntMatrix]

private lemma cramer_mulVec_self [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (M : Matrix n n R) (x : n → R) :
    M.cramer (M *ᵥ x) = M.det • x := by
  rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec_assoc, Matrix.one_mulVec]

private lemma castIntVec_mulVec {α β : Type*} [Fintype β]
    (M : Matrix α β ℤ) (v : β → ℤ) :
    FarkasHeight.castIntVec (M *ᵥ v) =
      FarkasHeight.castIntMatrix M *ᵥ FarkasHeight.castIntVec v := by
  funext a
  simp [FarkasHeight.castIntVec, FarkasHeight.castIntMatrix, Matrix.mulVec, dotProduct]

private lemma castIntMatrix_transpose {α β : Type*} (M : Matrix α β ℤ) :
    FarkasHeight.castIntMatrix Mᵀ = (FarkasHeight.castIntMatrix M)ᵀ := by
  ext a b
  rfl

private lemma castInt_dotProduct {α : Type*} [Fintype α] (u v : α → ℤ) :
    ((u ⬝ᵥ v : ℤ) : ℚ) = FarkasHeight.castIntVec u ⬝ᵥ FarkasHeight.castIntVec v := by
  simp [FarkasHeight.castIntVec, dotProduct]

private def violMatrix [DecidableEq k]
    (A : Matrix m n ℤ) (c : n → ℤ) (D : Matrix n k ℤ) :
    Matrix ((m ⊕ k) ⊕ Unit) ((n ⊕ n) ⊕ k) ℤ
  | Sum.inl (Sum.inl a), Sum.inl (Sum.inl i) => A a i
  | Sum.inl (Sum.inl a), Sum.inl (Sum.inr i) => -A a i
  | Sum.inl (Sum.inl _), Sum.inr _ => 0
  | Sum.inl (Sum.inr j), Sum.inl (Sum.inl i) => D i j
  | Sum.inl (Sum.inr j), Sum.inl (Sum.inr i) => -D i j
  | Sum.inl (Sum.inr j), Sum.inr j' => if j' = j then -1 else 0
  | Sum.inr (), Sum.inl (Sum.inl i) => -c i
  | Sum.inr (), Sum.inl (Sum.inr i) => c i
  | Sum.inr (), Sum.inr _ => 0

private def violRhs : (m ⊕ k) ⊕ Unit → ℤ
  | Sum.inl _ => 0
  | Sum.inr () => 1

private lemma violMatrix_neg_col [DecidableEq k]
    (A : Matrix m n ℤ) (c : n → ℤ) (D : Matrix n k ℤ)
    (row : (m ⊕ k) ⊕ Unit) (i : n) :
    violMatrix A c D row (Sum.inl (Sum.inr i)) =
      -violMatrix A c D row (Sum.inl (Sum.inl i)) := by
  rcases row with (a | j) | ⟨⟩ <;> simp [violMatrix]

private lemma castIntMatrix_violMatrix_mulVec_inl_inl [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℤ) (c : n → ℤ) (D : Matrix n k ℤ)
    (W : (n ⊕ n) ⊕ k → ℚ) (a : m) :
    (FarkasHeight.castIntMatrix (violMatrix A c D) *ᵥ W) (Sum.inl (Sum.inl a)) =
      (FarkasHeight.castIntMatrix A *ᵥ
        (fun i => W (Sum.inl (Sum.inl i)) - W (Sum.inl (Sum.inr i)))) a := by
  simp only [Matrix.mulVec, dotProduct, FarkasHeight.castIntMatrix, Matrix.map_apply,
    Fintype.sum_sum_type, violMatrix, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero,
    Int.cast_neg, neg_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma castIntMatrix_violMatrix_mulVec_inl_inr [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℤ) (c : n → ℤ) (D : Matrix n k ℤ)
    (W : (n ⊕ n) ⊕ k → ℚ) (j : k) :
    (FarkasHeight.castIntMatrix (violMatrix A c D) *ᵥ W) (Sum.inl (Sum.inr j)) =
      ((FarkasHeight.castIntMatrix D)ᵀ *ᵥ
        (fun i => W (Sum.inl (Sum.inl i)) - W (Sum.inl (Sum.inr i)))) j - W (Sum.inr j) := by
  simp only [Matrix.mulVec, dotProduct, FarkasHeight.castIntMatrix, Matrix.map_apply,
    Matrix.transpose_apply, Fintype.sum_sum_type, violMatrix, Int.cast_neg, neg_mul]
  have hslack :
      ∑ j' : k, ((if j' = j then (-1 : ℤ) else 0 : ℤ) : ℚ) * W (Sum.inr j') = -W (Sum.inr j) := by
    have hterm :
        ∀ j' : k, ((if j' = j then (-1 : ℤ) else 0 : ℤ) : ℚ) * W (Sum.inr j') =
          if j' = j then -W (Sum.inr j') else 0 := by
      intro j'
      split_ifs <;> simp
    simp_rw [hterm]
    simp
  rw [hslack, ← Finset.sum_add_distrib, sub_eq_add_neg]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma castIntMatrix_violMatrix_mulVec_inr [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℤ) (c : n → ℤ) (D : Matrix n k ℤ)
    (W : (n ⊕ n) ⊕ k → ℚ) :
    (FarkasHeight.castIntMatrix (violMatrix A c D) *ᵥ W) (Sum.inr ()) =
      -(FarkasHeight.castIntVec c ⬝ᵥ
        (fun i => W (Sum.inl (Sum.inl i)) - W (Sum.inl (Sum.inr i)))) := by
  simp only [Matrix.mulVec, dotProduct, FarkasHeight.castIntMatrix, FarkasHeight.castIntVec,
    Matrix.map_apply, Fintype.sum_sum_type, violMatrix, Int.cast_zero, zero_mul,
    Finset.sum_const_zero, add_zero, Int.cast_neg, neg_mul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

private def activeViolMatrix (A : Matrix m n ℤ) (c : n → ℤ) (D : Matrix n k ℤ)
    (J : Set k) (S : Set n) : Matrix ((m ⊕ J) ⊕ Unit) S ℤ
  | Sum.inl (Sum.inl a), i => A a i.1
  | Sum.inl (Sum.inr j), i => D i.1 j.1
  | Sum.inr (), i => -c i.1

private lemma activeViolMatrix_abs_le (A : Matrix m n ℤ) (c : n → ℤ) (D : Matrix n k ℤ)
    (J : Set k) (S : Set n) (H : ℕ)
    (hA : ∀ a i, |A a i| ≤ (H : ℤ))
    (hc : ∀ i, |c i| ≤ (H : ℤ))
    (hD : ∀ i j, |D i j| ≤ (H : ℤ)) :
    ∀ row i, |activeViolMatrix A c D J S row i| ≤ (H : ℤ) := by
  intro row i
  rcases row with (a | j) | ⟨⟩
  · exact hA a i.1
  · exact hD i.1 j.1
  · simpa [activeViolMatrix, abs_neg] using hc i.1

private def submoduleProdEquiv {M₁ M₂ R : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    [Field R] [Module R M₁] [Module R M₂]
    (p : Submodule R M₁) (q : Submodule R M₂) :
    (↥p × ↥q) ≃ₗ[R] ↥(p.prod q) where
  toFun x := ⟨(x.1.1, x.2.1), ⟨x.1.2, x.2.2⟩⟩
  invFun y := (⟨y.1.1, y.2.1⟩, ⟨y.1.2, y.2.2⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private lemma rank_activeViolMatrix_le [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℤ) (c : n → ℤ) (D : Matrix n k ℤ) (J : Set k) (S : Set n) [Fintype S] :
    (FarkasHeight.castIntMatrix (activeViolMatrix A c D J S)).rank ≤
      (OrbitSparsity.activeStackedMatrix
        (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D) J).rank + 1 := by
  classical
  let B : Matrix ((m ⊕ J) ⊕ Unit) S ℚ :=
    FarkasHeight.castIntMatrix (activeViolMatrix A c D J S)
  let M : Matrix (m ⊕ J) n ℚ :=
    OrbitSparsity.activeStackedMatrix
      (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D) J
  let e : ((m ⊕ J) ⊕ Unit → ℚ) ≃ₗ[ℚ] ((m ⊕ J → ℚ) × (Unit → ℚ)) :=
    LinearEquiv.sumArrowLequivProdArrow (m ⊕ J) Unit ℚ ℚ
  have hmap_le :
      Submodule.map e.toLinearMap (LinearMap.range B.mulVecLin) ≤
        (LinearMap.range M.mulVecLin).prod (⊤ : Submodule ℚ (Unit → ℚ)) := by
    rintro ⟨u, v⟩ ⟨w, ⟨g, rfl⟩, hwe⟩
    refine ⟨?_, trivial⟩
    let gExt : n → ℚ := fun i => if h : i ∈ S then g ⟨i, h⟩ else 0
    refine ⟨gExt, ?_⟩
    have hu : u = fun r : m ⊕ J => (B *ᵥ g) (Sum.inl r) := by
      have h1 := congrArg Prod.fst hwe
      simpa [e] using h1.symm
    rw [hu]
    funext r
    change (M *ᵥ gExt) r = (B *ᵥ g) (Sum.inl r)
    have hfilter :
        (M *ᵥ gExt) r = ∑ i ∈ Finset.univ.filter (fun i : n => i ∈ S), M r i * gExt i := by
      simp only [Matrix.mulVec, dotProduct]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hnot => ?_
      have hnotS : i ∉ S := by simpa using hnot
      simp [gExt, hnotS]
    have hbij :
        (B *ᵥ g) (Sum.inl r) =
          ∑ i ∈ Finset.univ.filter (fun i : n => i ∈ S), M r i * gExt i := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_bij (fun (i : S) _ => i.1)
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun i hi => ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
        (fun i _ => ?_)
      rcases r with a | ⟨j, hj⟩ <;>
        simp [B, M, gExt, i.2, activeViolMatrix, OrbitSparsity.activeStackedMatrix,
          OrbitSparsity.stackedMatrix, FarkasHeight.castIntMatrix]
    rw [hfilter, hbij]
  have h1 : B.rank =
      Module.finrank ℚ ↥(Submodule.map e.toLinearMap (LinearMap.range B.mulVecLin)) := by
    rw [Matrix.rank, LinearEquiv.finrank_map_eq]
  have h2 :
      Module.finrank ℚ ↥((LinearMap.range M.mulVecLin).prod (⊤ : Submodule ℚ (Unit → ℚ))) =
        M.rank + 1 := by
    rw [← LinearEquiv.finrank_eq
        (submoduleProdEquiv (LinearMap.range M.mulVecLin) (⊤ : Submodule ℚ (Unit → ℚ))),
      Module.finrank_prod, ← Matrix.rank, finrank_top, Module.finrank_pi, Fintype.card_unit]
  rw [h1, ← h2]
  exact Submodule.finrank_mono hmap_le

private lemma linearIndependent_activeViolMatrix [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]
    (A : Matrix m n ℤ) (c : n → ℤ) (D : Matrix n k ℤ)
    (W : (n ⊕ n) ⊕ k → ℚ)
    (hW_mul : FarkasHeight.castIntMatrix (violMatrix A c D) *ᵥ W = FarkasHeight.castIntVec violRhs)
    (hW_li : LinearIndependent ℚ
      (fun u : Function.support W => fun row =>
        FarkasHeight.castIntMatrix (violMatrix A c D) row u.1)) :
    LinearIndependent ℚ
      (fun i : Function.support (fun i : n => W (Sum.inl (Sum.inl i)) - W (Sum.inl (Sum.inr i))) =>
        fun row =>
          FarkasHeight.castIntMatrix
            (activeViolMatrix A c D
              {j : k | ((FarkasHeight.castIntMatrix D)ᵀ *ᵥ
                (fun i : n => W (Sum.inl (Sum.inl i)) - W (Sum.inl (Sum.inr i)))) j = 0}
              (Function.support (fun i : n => W (Sum.inl (Sum.inl i)) - W (Sum.inl (Sum.inr i)))))
            row i) := by
  classical
  let x : n → ℚ := fun i => W (Sum.inl (Sum.inl i)) - W (Sum.inl (Sum.inr i))
  let J : Set k := {j : k | ((FarkasHeight.castIntMatrix D)ᵀ *ᵥ x) j = 0}
  have hdisj : ∀ i : n,
      ¬ (Sum.inl (Sum.inl i) ∈ Function.support W ∧ Sum.inl (Sum.inr i) ∈ Function.support W) := by
    rintro i ⟨h1, h2⟩
    let u₁ : Function.support W := ⟨Sum.inl (Sum.inl i), h1⟩
    let u₂ : Function.support W := ⟨Sum.inl (Sum.inr i), h2⟩
    have hne : u₁ ≠ u₂ := by
      intro h
      have hv := congrArg Subtype.val h
      simp [u₁, u₂] at hv
    let g : Function.support W → ℚ := fun u => if u = u₁ ∨ u = u₂ then 1 else 0
    have hsum : ∑ u : Function.support W,
        g u • (fun row => FarkasHeight.castIntMatrix (violMatrix A c D) row u.1) = 0 := by
      funext row
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hpair : ∑ u : Function.support W,
          g u * FarkasHeight.castIntMatrix (violMatrix A c D) row u.1 =
          ∑ u ∈ ({u₁, u₂} : Finset (Function.support W)),
            g u * FarkasHeight.castIntMatrix (violMatrix A c D) row u.1 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu_not => ?_
        have hnot1 : u ≠ u₁ := fun h => hu_not (by simp [h])
        have hnot2 : u ≠ u₂ := fun h => hu_not (by simp [h])
        simp [g, hnot1, hnot2]
      rw [hpair, Finset.sum_pair hne]
      simp [g, u₁, u₂, FarkasHeight.castIntMatrix, violMatrix_neg_col]
    have hg0 := Fintype.linearIndependent_iff.mp hW_li g hsum u₁
    simp [g] at hg0
  have hsupp_pos : ∀ i : n, Sum.inl (Sum.inl i) ∈ Function.support W → i ∈ Function.support x := by
    intro i h1
    have h2 : Sum.inl (Sum.inr i) ∉ Function.support W := fun h2 => hdisj i ⟨h1, h2⟩
    have hW2 : W (Sum.inl (Sum.inr i)) = 0 := by simpa [Function.mem_support] using h2
    simp only [Function.mem_support, x, hW2, sub_zero]
    exact h1
  have hsupp_neg : ∀ i : n, Sum.inl (Sum.inr i) ∈ Function.support W → i ∈ Function.support x := by
    intro i h2
    have h1 : Sum.inl (Sum.inl i) ∉ Function.support W := fun h1 => hdisj i ⟨h1, h2⟩
    have hW1 : W (Sum.inl (Sum.inl i)) = 0 := by simpa [Function.mem_support] using h1
    simp only [Function.mem_support, x, hW1, zero_sub, neg_ne_zero]
    exact h2
  have hsupp_x_cases : ∀ i ∈ Function.support x,
      Sum.inl (Sum.inl i) ∈ Function.support W ∨ Sum.inl (Sum.inr i) ∈ Function.support W := by
    intro i hi
    by_contra hboth
    push_neg at hboth
    have h1 : W (Sum.inl (Sum.inl i)) = 0 := by simpa [Function.mem_support] using hboth.1
    have h2 : W (Sum.inl (Sum.inr i)) = 0 := by simpa [Function.mem_support] using hboth.2
    exact hi (by simp [x, h1, h2])
  have hslack_eq : ∀ j : k, ((FarkasHeight.castIntMatrix D)ᵀ *ᵥ x) j = W (Sum.inr j) := by
    intro j
    have hrow := congrFun hW_mul (Sum.inl (Sum.inr j))
    rw [castIntMatrix_violMatrix_mulVec_inl_inr] at hrow
    have h0 : ((FarkasHeight.castIntMatrix D)ᵀ *ᵥ x) j - W (Sum.inr j) = 0 := by
      simpa [violRhs, FarkasHeight.castIntVec] using hrow
    linarith
  rw [Fintype.linearIndependent_iff]
  intro g hsum
  let G : Function.support W → ℚ := fun u =>
    match hu : u.1 with
    | Sum.inl (Sum.inl i) => g ⟨i, hsupp_pos i (hu ▸ u.2)⟩
    | Sum.inl (Sum.inr i) => -g ⟨i, hsupp_neg i (hu ▸ u.2)⟩
    | Sum.inr j => ∑ i : Function.support x, g i * (D i.1 j : ℚ)
  let Gfull : (n ⊕ n) ⊕ k → ℚ := fun u =>
    if h : u ∈ Function.support W then G ⟨u, h⟩ else 0
  have hGfull_diff : ∀ i : n,
      Gfull (Sum.inl (Sum.inl i)) - Gfull (Sum.inl (Sum.inr i)) =
        if h : i ∈ Function.support x then g ⟨i, h⟩ else 0 := by
    intro i
    by_cases hi : i ∈ Function.support x
    · simp only [dif_pos hi]
      rcases hsupp_x_cases i hi with h1 | h2
      · have h2 : Sum.inl (Sum.inr i) ∉ Function.support W := fun h2 => hdisj i ⟨h1, h2⟩
        simp only [Gfull, dif_pos h1, dif_neg h2, G, sub_zero]
      · have h1 : Sum.inl (Sum.inl i) ∉ Function.support W := fun h1 => hdisj i ⟨h1, h2⟩
        simp only [Gfull, dif_neg h1, dif_pos h2, G, zero_sub, neg_neg]
    · have h1 : Sum.inl (Sum.inl i) ∉ Function.support W := fun h1 => hi (hsupp_pos i h1)
      have h2 : Sum.inl (Sum.inr i) ∉ Function.support W := fun h2 => hi (hsupp_neg i h2)
      simp only [dif_neg hi, Gfull, dif_neg h1, dif_neg h2, sub_self]
  have hGsum : ∑ u : Function.support W,
      G u • (fun row => FarkasHeight.castIntMatrix (violMatrix A c D) row u.1) = 0 := by
    funext row
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hto_full :
        ∑ u : Function.support W,
            G u * FarkasHeight.castIntMatrix (violMatrix A c D) row u.1 =
          ∑ u : (n ⊕ n) ⊕ k,
            Gfull u * FarkasHeight.castIntMatrix (violMatrix A c D) row u := by
      have hfilter :
          ∑ u : (n ⊕ n) ⊕ k,
              Gfull u * FarkasHeight.castIntMatrix (violMatrix A c D) row u =
            ∑ u ∈ Finset.univ.filter (fun u : (n ⊕ n) ⊕ k => u ∈ Function.support W),
              Gfull u * FarkasHeight.castIntMatrix (violMatrix A c D) row u := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun u _ hnot => ?_
        have hnotW : u ∉ Function.support W := by simpa using hnot
        simp only [Gfull, dif_neg hnotW, zero_mul]
      rw [hfilter]
      refine Finset.sum_bij (fun (u : Function.support W) _ => u.1)
        (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun u hu => ⟨⟨u, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _, rfl⟩)
        (fun u _ => by simp only [Gfull, dif_pos u.2])
    rw [hto_full, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hx_part :
        (∑ i : n, Gfull (Sum.inl (Sum.inl i)) *
            FarkasHeight.castIntMatrix (violMatrix A c D) row (Sum.inl (Sum.inl i))) +
          ∑ i : n, Gfull (Sum.inl (Sum.inr i)) *
            FarkasHeight.castIntMatrix (violMatrix A c D) row (Sum.inl (Sum.inr i)) =
          ∑ i : Function.support x,
            g i * FarkasHeight.castIntMatrix (violMatrix A c D) row (Sum.inl (Sum.inl i.1)) := by
      rw [← Finset.sum_add_distrib]
      have hcomb :
          ∑ i : n, (Gfull (Sum.inl (Sum.inl i)) *
              FarkasHeight.castIntMatrix (violMatrix A c D) row (Sum.inl (Sum.inl i)) +
            Gfull (Sum.inl (Sum.inr i)) *
              FarkasHeight.castIntMatrix (violMatrix A c D) row (Sum.inl (Sum.inr i))) =
            ∑ i : n, (if h : i ∈ Function.support x then g ⟨i, h⟩ else 0) *
              FarkasHeight.castIntMatrix (violMatrix A c D) row (Sum.inl (Sum.inl i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hGfull_diff i]
        simp only [FarkasHeight.castIntMatrix, Matrix.map_apply, violMatrix_neg_col, Int.cast_neg]
        ring
      rw [hcomb]
      have hfilter :
          ∑ i : n, (if h : i ∈ Function.support x then g ⟨i, h⟩ else 0) *
              FarkasHeight.castIntMatrix (violMatrix A c D) row (Sum.inl (Sum.inl i)) =
            ∑ i ∈ Finset.univ.filter (fun i : n => i ∈ Function.support x),
              (if h : i ∈ Function.support x then g ⟨i, h⟩ else 0) *
                FarkasHeight.castIntMatrix (violMatrix A c D) row (Sum.inl (Sum.inl i)) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hnot => ?_
        have hnotx : i ∉ Function.support x := by simpa using hnot
        simp [hnotx]
      rw [hfilter]
      symm
      refine Finset.sum_bij (fun (i : Function.support x) _ => i.1)
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun i hi => ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
        (fun i _ => by simp [i.2])
    rw [hx_part]
    rcases row with (a | j) | ⟨⟩
    · have h0 := congrFun hsum (Sum.inl (Sum.inl a))
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        FarkasHeight.castIntMatrix, Matrix.map_apply, activeViolMatrix] at h0
      simpa [FarkasHeight.castIntMatrix, violMatrix] using h0
    · have hslack_sum :
          ∑ j' : k, Gfull (Sum.inr j') *
              FarkasHeight.castIntMatrix (violMatrix A c D) (Sum.inl (Sum.inr j)) (Sum.inr j') =
            -Gfull (Sum.inr j) := by
        have hterm :
            ∀ j' : k, Gfull (Sum.inr j') *
                FarkasHeight.castIntMatrix (violMatrix A c D) (Sum.inl (Sum.inr j)) (Sum.inr j') =
              if j' = j then -Gfull (Sum.inr j') else 0 := by
          intro j'
          simp only [FarkasHeight.castIntMatrix, Matrix.map_apply, violMatrix]
          split_ifs <;> simp
        simp_rw [hterm]
        simp
      rw [hslack_sum]
      by_cases hjW : Sum.inr j ∈ Function.support W
      · simp only [Gfull, dif_pos hjW, G, FarkasHeight.castIntMatrix, Matrix.map_apply, violMatrix,
          add_neg_cancel]
      · have hjJ : j ∈ J := by
          change ((FarkasHeight.castIntMatrix D)ᵀ *ᵥ x) j = 0
          rw [hslack_eq j]
          simpa [Function.mem_support] using hjW
        have h0 := congrFun hsum (Sum.inl (Sum.inr ⟨j, hjJ⟩))
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          FarkasHeight.castIntMatrix, Matrix.map_apply, activeViolMatrix] at h0
        simp only [Gfull, dif_neg hjW, neg_zero, add_zero, FarkasHeight.castIntMatrix,
          Matrix.map_apply, violMatrix]
        exact h0
    · have h0 := congrFun hsum (Sum.inr ())
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        FarkasHeight.castIntMatrix, Matrix.map_apply, activeViolMatrix] at h0
      simpa [FarkasHeight.castIntMatrix, violMatrix] using h0
  have hG0 : ∀ u : Function.support W, G u = 0 :=
    Fintype.linearIndependent_iff.mp hW_li G hGsum
  intro i
  rcases hsupp_x_cases i.1 i.2 with h1 | h2
  · simpa [G] using hG0 ⟨Sum.inl (Sum.inl i.1), h1⟩
  · have hneg : -g i = 0 := by simpa [G] using hG0 ⟨Sum.inl (Sum.inr i.1), h2⟩
    exact neg_eq_zero.mp hneg

/-- A rational violation witness for integer data of magnitude at most `H` gives an integer vector `z`.
This vector satisfies `A *ᵥ z = 0`, `0 ≤ (Dᵀ *ᵥ z) j`, and `c ⬝ᵥ z ≤ -1`.
Each coordinate of `z` has absolute value at most `(r - 1)! * H^(r - 1)` for support size `r`. -/
theorem exists_bounded_violation_certificate_of_witness
    [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℤ) (c : n → ℤ) (D : Matrix n k ℤ) (H : ℕ)
    (hA : ∀ a i, |A a i| ≤ (H : ℤ))
    (hc : ∀ i, |c i| ≤ (H : ℤ))
    (hD : ∀ i j, |D i j| ≤ (H : ℤ))
    (x₀ : n → ℚ)
    (hx₀_ker : FarkasHeight.castIntMatrix A *ᵥ x₀ = 0)
    (hx₀_cone : ∀ j : k, 0 ≤ ((FarkasHeight.castIntMatrix D)ᵀ *ᵥ x₀) j)
    (hx₀_neg : FarkasHeight.castIntVec c ⬝ᵥ x₀ < 0) :
    ∃ z : n → ℤ,
      RationalFarkas.checkViolation
        (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntVec c) (FarkasHeight.castIntMatrix D)
        (FarkasHeight.castIntVec z) = true ∧
      A *ᵥ z = 0 ∧
      (∀ j : k, 0 ≤ (Dᵀ *ᵥ z) j) ∧
      c ⬝ᵥ z ≤ -1 ∧
      Function.support z ⊆ Function.support x₀ ∧
      1 ≤ Set.ncard (Function.support z) ∧
      Set.ncard (Function.support z) ≤
        (OrbitSparsity.activeStackedMatrix
          (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D)
          {j : k | (Dᵀ *ᵥ z) j = 0}).rank + 1 ∧
      Set.ncard (Function.support z) ≤
        (OrbitSparsity.stackedMatrix
          (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D)).rank + 1 ∧
      Set.ncard (Function.support z) ≤
        (FarkasHeight.castIntMatrix A).rank + (FarkasHeight.castIntMatrix D).rank + 1 ∧
      Set.ncard (Function.support z) ≤ (FarkasHeight.castIntMatrix A).rank + Fintype.card k + 1 ∧
      Set.ncard (Function.support z) ≤ Fintype.card m + Fintype.card k + 1 ∧
      Set.ncard (Function.support z) ≤ Fintype.card n ∧
      (∀ i : n, (z i).natAbs ≤
        (Set.ncard (Function.support z) - 1).factorial *
          H ^ (Set.ncard (Function.support z) - 1)) ∧
      (∀ i : n, (z i).natAbs ≤
        ((OrbitSparsity.activeStackedMatrix
          (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D)
          {j : k | (Dᵀ *ᵥ z) j = 0}).rank).factorial *
          H ^ (OrbitSparsity.activeStackedMatrix
            (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D)
            {j : k | (Dᵀ *ᵥ z) j = 0}).rank) ∧
      (∀ i : n, (z i).natAbs ≤
        ((OrbitSparsity.stackedMatrix
          (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D)).rank).factorial *
          H ^ (OrbitSparsity.stackedMatrix
            (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D)).rank) ∧
      (∀ i : n, (z i).natAbs ≤ (Fintype.card n - 1).factorial * H ^ (Fintype.card n - 1)) ∧
      (∀ i : n, (z i).natAbs ≤ (Fintype.card n).factorial * (max 1 H) ^ Fintype.card n) ∧
      (c ⬝ᵥ z).natAbs ≤
        (Set.ncard (Function.support z)).factorial * H ^ Set.ncard (Function.support z) := by
  classical
  let α : ℚ := -(FarkasHeight.castIntVec c ⬝ᵥ x₀)
  have hα_pos : 0 < α := neg_pos.mpr hx₀_neg
  let x₁ : n → ℚ := α⁻¹ • x₀
  have hx₁_ker : FarkasHeight.castIntMatrix A *ᵥ x₁ = 0 := by
    simp [x₁, Matrix.mulVec_smul, hx₀_ker]
  have hx₁_cone : ∀ j : k, 0 ≤ ((FarkasHeight.castIntMatrix D)ᵀ *ᵥ x₁) j := by
    intro j
    simp only [x₁, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hα_pos.le) (hx₀_cone j)
  have hx₁_dot : FarkasHeight.castIntVec c ⬝ᵥ x₁ = -1 := by
    simp only [x₁, dotProduct_smul, smul_eq_mul]
    have hneg : FarkasHeight.castIntVec c ⬝ᵥ x₀ = -α := by
      simp [α]
    rw [hneg, mul_neg, inv_mul_cancel₀ hα_pos.ne']
  have hsupp_x₁ : Function.support x₁ = Function.support x₀ := by
    ext i
    simp [x₁, Function.mem_support, hα_pos.ne']
  let W₁ : (n ⊕ n) ⊕ k → ℚ := fun u =>
    match u with
    | Sum.inl (Sum.inl i) => max (x₁ i) 0
    | Sum.inl (Sum.inr i) => max (-x₁ i) 0
    | Sum.inr j => ((FarkasHeight.castIntMatrix D)ᵀ *ᵥ x₁) j
  have hW₁_nn : ∀ u, 0 ≤ W₁ u := by
    intro u
    rcases u with (i | i) | j
    · exact le_max_right _ _
    · exact le_max_right _ _
    · exact hx₁_cone j
  have hW₁_diff : (fun i : n => W₁ (Sum.inl (Sum.inl i)) - W₁ (Sum.inl (Sum.inr i))) = x₁ := by
    funext i
    dsimp only [W₁]
    rcases le_total 0 (x₁ i) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  have hW₁_eq : FarkasHeight.castIntMatrix (violMatrix A c D) *ᵥ W₁ =
      FarkasHeight.castIntVec violRhs := by
    funext row
    rcases row with (a | j) | ⟨⟩
    · rw [castIntMatrix_violMatrix_mulVec_inl_inl, hW₁_diff, hx₁_ker]
      simp [violRhs, FarkasHeight.castIntVec]
    · rw [castIntMatrix_violMatrix_mulVec_inl_inr, hW₁_diff]
      simp [W₁, violRhs, FarkasHeight.castIntVec]
    · rw [castIntMatrix_violMatrix_mulVec_inr, hW₁_diff, hx₁_dot]
      simp [violRhs, FarkasHeight.castIntVec]
  obtain ⟨W, hW_nn, hW_mul, hW_supp, hW_li⟩ :=
    FarkasHeight.prune_cone_linearIndependent
      (FarkasHeight.castIntMatrix (violMatrix A c D))
      (FarkasHeight.castIntVec violRhs) W₁ hW₁_nn hW₁_eq
  let x : n → ℚ := fun i => W (Sum.inl (Sum.inl i)) - W (Sum.inl (Sum.inr i))
  have hx_ker : FarkasHeight.castIntMatrix A *ᵥ x = 0 := by
    funext a
    have hrow := congrFun hW_mul (Sum.inl (Sum.inl a))
    rw [castIntMatrix_violMatrix_mulVec_inl_inl] at hrow
    simpa [x, violRhs, FarkasHeight.castIntVec] using hrow
  have hx_cone_eq : ∀ j : k, ((FarkasHeight.castIntMatrix D)ᵀ *ᵥ x) j = W (Sum.inr j) := by
    intro j
    have hrow := congrFun hW_mul (Sum.inl (Sum.inr j))
    rw [castIntMatrix_violMatrix_mulVec_inl_inr] at hrow
    have h0 : ((FarkasHeight.castIntMatrix D)ᵀ *ᵥ x) j - W (Sum.inr j) = 0 := by
      simpa [x, violRhs, FarkasHeight.castIntVec] using hrow
    linarith
  have hx_cone : ∀ j : k, 0 ≤ ((FarkasHeight.castIntMatrix D)ᵀ *ᵥ x) j := fun j =>
    (hx_cone_eq j).symm ▸ hW_nn (Sum.inr j)
  have hx_dot : FarkasHeight.castIntVec c ⬝ᵥ x = -1 := by
    have hrow := congrFun hW_mul (Sum.inr ())
    rw [castIntMatrix_violMatrix_mulVec_inr] at hrow
    have h1 : -(FarkasHeight.castIntVec c ⬝ᵥ x) = 1 := by
      simpa [x, violRhs, FarkasHeight.castIntVec] using hrow
    linarith
  have hsupp_x_sub : Function.support x ⊆ Function.support x₀ := by
    rw [← hsupp_x₁]
    intro i hi
    have hnot : ¬ (W (Sum.inl (Sum.inl i)) = 0 ∧ W (Sum.inl (Sum.inr i)) = 0) := by
      rintro ⟨h1, h2⟩
      exact hi (by simp [x, h1, h2])
    by_contra hx₁0
    have hx₁_zero : x₁ i = 0 := by simpa [Function.mem_support] using hx₁0
    have hW₁_pos : W₁ (Sum.inl (Sum.inl i)) = 0 := by simp [W₁, hx₁_zero]
    have hW₁_neg : W₁ (Sum.inl (Sum.inr i)) = 0 := by simp [W₁, hx₁_zero]
    have hW_pos : W (Sum.inl (Sum.inl i)) = 0 := by
      by_contra hne
      have hmem : Sum.inl (Sum.inl i) ∈ Function.support W₁ := hW_supp hne
      exact hmem hW₁_pos
    have hW_neg : W (Sum.inl (Sum.inr i)) = 0 := by
      by_contra hne
      have hmem : Sum.inl (Sum.inr i) ∈ Function.support W₁ := hW_supp hne
      exact hmem hW₁_neg
    exact hnot ⟨hW_pos, hW_neg⟩
  let J : Set k := {j : k | ((FarkasHeight.castIntMatrix D)ᵀ *ᵥ x) j = 0}
  let Bz : Matrix ((m ⊕ J) ⊕ Unit) (Function.support x) ℤ :=
    activeViolMatrix A c D J (Function.support x)
  let Bq : Matrix ((m ⊕ J) ⊕ Unit) (Function.support x) ℚ := FarkasHeight.castIntMatrix Bz
  have hB_col : LinearIndependent ℚ (fun i : Function.support x => fun row => Bq row i) :=
    linearIndependent_activeViolMatrix A c D W hW_mul hW_li
  obtain ⟨rowIdx, hrow_inj, hMq_det_ne⟩ :=
    FarkasHeight.exists_nonsingular_row_submatrix Bq hB_col
  let Mz : Matrix (Function.support x) (Function.support x) ℤ := Bz.submatrix rowIdx id
  let Mq : Matrix (Function.support x) (Function.support x) ℚ := FarkasHeight.castIntMatrix Mz
  have hMq_eq : Mq = Bq.submatrix rowIdx id := rfl
  have hMz_det_cast : Mq.det = (Mz.det : ℚ) := det_castIntMatrix Mz
  have hMz_det_ne : Mz.det ≠ 0 := by
    intro h0
    apply hMq_det_ne
    rw [← hMq_eq, hMz_det_cast, h0, Int.cast_zero]
  let vz : Function.support x → ℤ := fun s =>
    match rowIdx s with
    | Sum.inl _ => 0
    | Sum.inr () => 1
  let xs : Function.support x → ℚ := fun s => x s.1
  have hMq_mul : Mq *ᵥ xs = FarkasHeight.castIntVec vz := by
    funext s
    have hsum_eq :
        (Mq *ᵥ xs) s = ∑ i : n,
          (match rowIdx s with
          | Sum.inl (Sum.inl a) => (A a i : ℚ)
          | Sum.inl (Sum.inr j) => (D i j.1 : ℚ)
          | Sum.inr () => -(c i : ℚ)) * x i := by
      have hfilter :
          ∑ i : n,
              (match rowIdx s with
              | Sum.inl (Sum.inl a) => (A a i : ℚ)
              | Sum.inl (Sum.inr j) => (D i j.1 : ℚ)
              | Sum.inr () => -(c i : ℚ)) * x i =
            ∑ i ∈ Finset.univ.filter (fun i : n => x i ≠ 0),
              (match rowIdx s with
              | Sum.inl (Sum.inl a) => (A a i : ℚ)
              | Sum.inl (Sum.inr j) => (D i j.1 : ℚ)
              | Sum.inr () => -(c i : ℚ)) * x i := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hnot => ?_
        have hx0 : x i = 0 := by simpa using hnot
        simp [hx0]
      rw [hfilter]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_bij (fun (i : Function.support x) _ => i.1)
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun i hi => ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
        (fun i _ => ?_)
      cases hrow : rowIdx s with
      | inl r =>
        cases r with
        | inl a => simp [Mq, Mz, Bz, xs, activeViolMatrix, FarkasHeight.castIntMatrix, hrow]
        | inr j => simp [Mq, Mz, Bz, xs, activeViolMatrix, FarkasHeight.castIntMatrix, hrow]
      | inr u =>
        cases u
        simp [Mq, Mz, Bz, xs, activeViolMatrix, FarkasHeight.castIntMatrix, hrow]
    rw [hsum_eq]
    cases hrow : rowIdx s with
    | inl r =>
      cases r with
      | inl a =>
        have ha := congrFun hx_ker a
        simpa [vz, hrow, FarkasHeight.castIntMatrix, FarkasHeight.castIntVec,
          Matrix.mulVec, dotProduct] using ha
      | inr j =>
        have hj : ((FarkasHeight.castIntMatrix D)ᵀ *ᵥ x) j.1 = 0 := j.2
        simpa [vz, hrow, FarkasHeight.castIntMatrix, FarkasHeight.castIntVec,
          Matrix.mulVec, dotProduct] using hj
    | inr u =>
      cases u
      have hneg : ∑ i : n, -(c i : ℚ) * x i = -(FarkasHeight.castIntVec c ⬝ᵥ x) := by
        simp only [FarkasHeight.castIntVec, dotProduct, neg_mul, Finset.sum_neg_distrib]
      rw [hneg, hx_dot]
      simp [vz, hrow, FarkasHeight.castIntVec]
  have hcramer : Mq.det • xs = Mq.cramer (FarkasHeight.castIntVec vz) := by
    rw [← hMq_mul, cramer_mulVec_self]
  have hex_s₀ : ∃ s₀ : Function.support x, rowIdx s₀ = Sum.inr () := by
    by_contra hno
    push_neg at hno
    have hvz0 : vz = 0 := by
      funext s
      cases hrow : rowIdx s with
      | inl r => simp [vz, hrow]
      | inr u =>
        cases u
        exact (hno s hrow).elim
    have hmul0 : Mq *ᵥ xs = 0 := by
      rw [hMq_mul, hvz0]
      funext s
      simp [FarkasHeight.castIntVec]
    have hxs0 : xs = 0 := by
      have hsmul : Mq.det • xs = 0 := by
        rw [← cramer_mulVec_self Mq xs, hmul0, map_zero]
      have hdet_ne : Mq.det ≠ 0 := by
        rw [hMz_det_cast]
        exact Int.cast_ne_zero.mpr hMz_det_ne
      exact (smul_eq_zero.mp hsmul).resolve_left hdet_ne
    have hx0 : x = 0 := by
      funext i
      by_cases hi : i ∈ Function.support x
      · exact congrFun hxs0 ⟨i, hi⟩
      · simpa [Function.mem_support] using hi
    have hdot0 : FarkasHeight.castIntVec c ⬝ᵥ x = 0 := by
      rw [hx0, dotProduct_zero]
    linarith [hx_dot, hdot0]
  obtain ⟨s₀, hs₀⟩ := hex_s₀
  have hvz_s₀ : |vz s₀| ≤ 1 := by
    simp [vz, hs₀]
  have hvz_off : ∀ s : Function.support x, s ≠ s₀ → vz s = 0 := by
    intro s hs
    cases hrow : rowIdx s with
    | inl r => simp [vz, hrow]
    | inr u =>
      cases u
      exact (hs (hrow_inj (hrow.trans hs₀.symm))).elim
  let d : ℕ := Mz.det.natAbs
  have hd_pos : 0 < d := Int.natAbs_pos.mpr hMz_det_ne
  let sgn : ℤ := if 0 < Mz.det then 1 else -1
  have hsgn_abs : |sgn| = 1 := by
    dsimp only [sgn]
    split_ifs <;> simp
  have hsgn_mul : sgn * Mz.det = (d : ℤ) := by
    dsimp only [sgn, d]
    split_ifs with hpos
    · rw [one_mul, ← Int.abs_eq_natAbs, abs_of_pos hpos]
    · have hneg : Mz.det < 0 := lt_of_le_of_ne (not_lt.mp hpos) hMz_det_ne
      rw [neg_one_mul, ← Int.abs_eq_natAbs, abs_of_neg hneg]
  let z : n → ℤ := fun i =>
    if h : i ∈ Function.support x then sgn * Mz.cramer vz ⟨i, h⟩ else 0
  have hz_cast : FarkasHeight.castIntVec z = (d : ℚ) • x := by
    funext i
    by_cases hi : i ∈ Function.support x
    · have hc_i : (Mz.det : ℚ) * x i = (Mz.cramer vz ⟨i, hi⟩ : ℚ) := by
        have h1 := congrFun hcramer ⟨i, hi⟩
        simpa only [Pi.smul_apply, smul_eq_mul, xs, hMz_det_cast, Mq, cramer_castIntMatrix] using h1
      simp only [FarkasHeight.castIntVec, z, dif_pos hi, Int.cast_mul, Pi.smul_apply, smul_eq_mul]
      rw [← hc_i, ← mul_assoc]
      have hcast_sgn : (sgn : ℚ) * (Mz.det : ℚ) = (d : ℚ) := by
        have h := congrArg ((↑) : ℤ → ℚ) hsgn_mul
        simpa using h
      rw [hcast_sgn]
    · have hx0 : x i = 0 := by simpa [Function.mem_support] using hi
      simp [FarkasHeight.castIntVec, z, dif_neg hi, hx0]
  have hdQ_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd_pos
  have hz_ker : A *ᵥ z = 0 := by
    funext a
    apply Int.cast_injective (α := ℚ)
    have h1 := congrFun (castIntVec_mulVec A z) a
    rw [hz_cast, Matrix.mulVec_smul, hx_ker] at h1
    simpa [FarkasHeight.castIntVec] using h1
  have hz_cone : ∀ j : k, 0 ≤ (Dᵀ *ᵥ z) j := by
    intro j
    have h1 : (((Dᵀ *ᵥ z) j : ℤ) : ℚ) = (d : ℚ) * ((FarkasHeight.castIntMatrix D)ᵀ *ᵥ x) j := by
      have h := congrFun (castIntVec_mulVec Dᵀ z) j
      rw [castIntMatrix_transpose, hz_cast, Matrix.mulVec_smul] at h
      simpa [FarkasHeight.castIntVec] using h
    have hnnQ : (0 : ℚ) ≤ (((Dᵀ *ᵥ z) j : ℤ) : ℚ) := by
      rw [h1]
      exact mul_nonneg hdQ_pos.le (hx_cone j)
    exact_mod_cast hnnQ
  have hz_dot_eq : c ⬝ᵥ z = -(d : ℤ) := by
    apply Int.cast_injective (α := ℚ)
    rw [castInt_dotProduct, hz_cast, dotProduct_smul, smul_eq_mul, hx_dot]
    simp
  have hz_dot_le : c ⬝ᵥ z ≤ -1 := by
    rw [hz_dot_eq]
    omega
  have hz_dot_negQ : FarkasHeight.castIntVec c ⬝ᵥ FarkasHeight.castIntVec z < 0 := by
    rw [← castInt_dotProduct]
    exact_mod_cast (show c ⬝ᵥ z < 0 by omega)
  have hz_cert : RationalFarkas.checkViolation
      (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntVec c) (FarkasHeight.castIntMatrix D)
      (FarkasHeight.castIntVec z) = true := by
    rw [RationalFarkas.checkViolation_eq_true_iff]
    refine ⟨?_, ?_, hz_dot_negQ⟩
    · rw [← castIntVec_mulVec, hz_ker]
      funext a
      simp [FarkasHeight.castIntVec]
    · intro j
      rw [← castIntMatrix_transpose, ← castIntVec_mulVec]
      unfold FarkasHeight.castIntVec
      exact_mod_cast hz_cone j
  have hsupp_eq : Function.support z = Function.support x := by
    ext i
    simp only [Function.mem_support]
    have hcast_i := congrFun hz_cast i
    simp only [FarkasHeight.castIntVec, Pi.smul_apply, smul_eq_mul] at hcast_i
    constructor
    · intro hzi hx0
      apply hzi
      apply Int.cast_injective (α := ℚ)
      rw [hcast_i, hx0, mul_zero, Int.cast_zero]
    · intro hxi hz0
      apply hxi
      have h0 : (d : ℚ) * x i = 0 := by
        rw [← hcast_i, hz0, Int.cast_zero]
      exact (mul_eq_zero.mp h0).resolve_left hdQ_pos.ne'
  have hact_eq : {j : k | (Dᵀ *ᵥ z) j = 0} = J := by
    ext j
    simp only [Set.mem_setOf_eq, J]
    have h1 : (((Dᵀ *ᵥ z) j : ℤ) : ℚ) = (d : ℚ) * ((FarkasHeight.castIntMatrix D)ᵀ *ᵥ x) j := by
      have h := congrFun (castIntVec_mulVec Dᵀ z) j
      rw [castIntMatrix_transpose, hz_cast, Matrix.mulVec_smul] at h
      simpa [FarkasHeight.castIntVec] using h
    constructor
    · intro h0
      have hq : (d : ℚ) * ((FarkasHeight.castIntMatrix D)ᵀ *ᵥ x) j = 0 := by
        rw [← h1, h0, Int.cast_zero]
      exact (mul_eq_zero.mp hq).resolve_left hdQ_pos.ne'
    · intro h0
      apply Int.cast_injective (α := ℚ)
      rw [h1, h0, mul_zero, Int.cast_zero]
  have hcard_eq : Fintype.card (Function.support x) = Set.ncard (Function.support z) := by
    rw [hsupp_eq]
    symm
    exact (Set.ncard_eq_toFinset_card' (Function.support x)).trans (by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp))
  have hcard_pos : 1 ≤ Set.ncard (Function.support z) := by
    rw [← hcard_eq]
    exact Fintype.card_pos_iff.mpr ⟨s₀⟩
  have hB_inj : Function.Injective Bq.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have hsum : ∑ i : Function.support x, u i • (fun row => Bq row i) = 0 := by
      funext row
      have hrow := congrFun hu row
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        mul_comm] using hrow
    exact funext (Fintype.linearIndependent_iff.mp hB_col u hsum)
  have hB_rank : Bq.rank = Set.ncard (Function.support z) := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hB_inj, Module.finrank_pi, hcard_eq]
  have hcard_act :
      Set.ncard (Function.support z) ≤
        (OrbitSparsity.activeStackedMatrix
          (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D)
          {j : k | (Dᵀ *ᵥ z) j = 0}).rank + 1 := by
    rw [hact_eq, ← hB_rank]
    exact rank_activeViolMatrix_le A c D J (Function.support x)
  have hcard_stack :
      Set.ncard (Function.support z) ≤
        (OrbitSparsity.stackedMatrix
          (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D)).rank + 1 :=
    hcard_act.trans (Nat.add_le_add_right (OrbitSparsity.rank_activeStackedMatrix_le _ _ _) 1)
  have hcard_add :
      Set.ncard (Function.support z) ≤
        (FarkasHeight.castIntMatrix A).rank + (FarkasHeight.castIntMatrix D).rank + 1 :=
    hcard_stack.trans (Nat.add_le_add_right (OrbitSparsity.rank_stackedMatrix_le_add_rank _ _) 1)
  have hcard_rk_k :
      Set.ncard (Function.support z) ≤
        (FarkasHeight.castIntMatrix A).rank + Fintype.card k + 1 :=
    hcard_stack.trans
      (Nat.add_le_add_right (OrbitSparsity.rank_stackedMatrix_le_rank_add_card _ _) 1)
  have hcard_m_k :
      Set.ncard (Function.support z) ≤ Fintype.card m + Fintype.card k + 1 :=
    hcard_stack.trans
      (Nat.add_le_add_right (OrbitSparsity.rank_stackedMatrix_le_card_add_card _ _) 1)
  have hcard_n : Set.ncard (Function.support z) ≤ Fintype.card n := by
    rw [← hcard_eq]
    exact Fintype.card_subtype_le _
  have hH_pos : 1 ≤ H := by
    by_contra hH0
    have hH_eq : H = 0 := by omega
    have hc0 : c = 0 := by
      funext i
      have hi := hc i
      rw [hH_eq] at hi
      exact abs_nonpos_iff.mp hi
    have hdot0 : c ⬝ᵥ z = 0 := by
      rw [hc0, zero_dotProduct]
    omega
  have hMz_bound : ∀ s t : Function.support x, |Mz s t| ≤ (H : ℤ) :=
    fun s t => activeViolMatrix_abs_le A c D J (Function.support x) H hA hc hD (rowIdx s) t
  have hz_r : ∀ i : n, (z i).natAbs ≤
      (Set.ncard (Function.support z) - 1).factorial *
        H ^ (Set.ncard (Function.support z) - 1) := by
    intro i
    by_cases hi : i ∈ Function.support x
    · have habs_i : (z i).natAbs = (Mz.cramer vz ⟨i, hi⟩).natAbs := by
        simp only [z, dif_pos hi, Int.natAbs_mul]
        have hsgn_nat : sgn.natAbs = 1 := by
          have h : ((sgn.natAbs : ℕ) : ℤ) = 1 := by
            rw [Int.natCast_natAbs, hsgn_abs]
          exact Int.ofNat.inj h
        rw [hsgn_nat, one_mul]
      rw [habs_i, ← hcard_eq]
      exact natAbs_cramer_single_le_factorial_mul_pow Mz vz s₀ H hMz_bound hvz_s₀ hvz_off ⟨i, hi⟩
    · simp only [z, dif_neg hi, Int.natAbs_zero]
      exact Nat.zero_le _
  have hsub_act :
      Set.ncard (Function.support z) - 1 ≤
        (OrbitSparsity.activeStackedMatrix
          (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D)
          {j : k | (Dᵀ *ᵥ z) j = 0}).rank := by
    omega
  have hmono_act :
      (Set.ncard (Function.support z) - 1).factorial *
          H ^ (Set.ncard (Function.support z) - 1) ≤
        ((OrbitSparsity.activeStackedMatrix
          (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D)
          {j : k | (Dᵀ *ᵥ z) j = 0}).rank).factorial *
          H ^ (OrbitSparsity.activeStackedMatrix
            (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D)
            {j : k | (Dᵀ *ᵥ z) j = 0}).rank :=
    factorial_mul_pow_le_of_pos _ _ H hsub_act hH_pos
  have hmono_stack :
      ((OrbitSparsity.activeStackedMatrix
          (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D)
          {j : k | (Dᵀ *ᵥ z) j = 0}).rank).factorial *
          H ^ (OrbitSparsity.activeStackedMatrix
            (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D)
            {j : k | (Dᵀ *ᵥ z) j = 0}).rank ≤
        ((OrbitSparsity.stackedMatrix
          (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D)).rank).factorial *
          H ^ (OrbitSparsity.stackedMatrix
            (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D)).rank :=
    factorial_mul_pow_le_of_pos _ _ H (OrbitSparsity.rank_activeStackedMatrix_le _ _ _) hH_pos
  have hmono_n1 :
      (Set.ncard (Function.support z) - 1).factorial *
          H ^ (Set.ncard (Function.support z) - 1) ≤
        (Fintype.card n - 1).factorial * H ^ (Fintype.card n - 1) :=
    factorial_mul_pow_le_of_pos _ _ H (by omega) hH_pos
  have hmono_n :
      (Fintype.card n - 1).factorial * H ^ (Fintype.card n - 1) ≤
        (Fintype.card n).factorial * (max 1 H) ^ Fintype.card n :=
    FarkasHeight.factorial_mul_pow_le _ _ H (Nat.sub_le _ _)
  have hdot_bound :
      (c ⬝ᵥ z).natAbs ≤
        (Set.ncard (Function.support z)).factorial * H ^ Set.ncard (Function.support z) := by
    rw [hz_dot_eq, Int.natAbs_neg, Int.natAbs_natCast, ← hcard_eq]
    exact FarkasHeight.natAbs_det_le_factorial_mul_pow Mz H hMz_bound
  exact ⟨z, hz_cert, hz_ker, hz_cone, hz_dot_le, hsupp_eq.symm ▸ hsupp_x_sub,
    hcard_pos, hcard_act, hcard_stack, hcard_add, hcard_rk_k, hcard_m_k, hcard_n,
    hz_r,
    fun i => (hz_r i).trans hmono_act,
    fun i => ((hz_r i).trans hmono_act).trans hmono_stack,
    fun i => (hz_r i).trans hmono_n1,
    fun i => ((hz_r i).trans hmono_n1).trans hmono_n,
    hdot_bound⟩

/-- An invalid linear implication on integer data of magnitude at most `H` gives an integer vector `z`.
This vector satisfies `A *ᵥ z = 0`, `0 ≤ (Dᵀ *ᵥ z) j`, and `c ⬝ᵥ z ≤ -1`.
Each coordinate of `z` has absolute value at most `(r - 1)! * H^(r - 1)` for support size `r`. -/
theorem exists_bounded_violation_certificate
    [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℤ) (c : n → ℤ) (D : Matrix n k ℤ) (H : ℕ)
    (hA : ∀ a i, |A a i| ≤ (H : ℤ))
    (hc : ∀ i, |c i| ≤ (H : ℤ))
    (hD : ∀ i j, |D i j| ≤ (H : ℤ))
    (hfail : ¬ RationalFarkas.RealImplies
      (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntVec c) (FarkasHeight.castIntMatrix D)) :
    ∃ z : n → ℤ,
      RationalFarkas.checkViolation
        (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntVec c) (FarkasHeight.castIntMatrix D)
        (FarkasHeight.castIntVec z) = true ∧
      A *ᵥ z = 0 ∧
      (∀ j : k, 0 ≤ (Dᵀ *ᵥ z) j) ∧
      c ⬝ᵥ z ≤ -1 ∧
      1 ≤ Set.ncard (Function.support z) ∧
      Set.ncard (Function.support z) ≤
        (OrbitSparsity.activeStackedMatrix
          (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D)
          {j : k | (Dᵀ *ᵥ z) j = 0}).rank + 1 ∧
      Set.ncard (Function.support z) ≤
        (OrbitSparsity.stackedMatrix
          (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D)).rank + 1 ∧
      Set.ncard (Function.support z) ≤
        (FarkasHeight.castIntMatrix A).rank + (FarkasHeight.castIntMatrix D).rank + 1 ∧
      Set.ncard (Function.support z) ≤ (FarkasHeight.castIntMatrix A).rank + Fintype.card k + 1 ∧
      Set.ncard (Function.support z) ≤ Fintype.card m + Fintype.card k + 1 ∧
      Set.ncard (Function.support z) ≤ Fintype.card n ∧
      (∀ i : n, (z i).natAbs ≤
        (Set.ncard (Function.support z) - 1).factorial *
          H ^ (Set.ncard (Function.support z) - 1)) ∧
      (∀ i : n, (z i).natAbs ≤
        ((OrbitSparsity.activeStackedMatrix
          (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D)
          {j : k | (Dᵀ *ᵥ z) j = 0}).rank).factorial *
          H ^ (OrbitSparsity.activeStackedMatrix
            (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D)
            {j : k | (Dᵀ *ᵥ z) j = 0}).rank) ∧
      (∀ i : n, (z i).natAbs ≤
        ((OrbitSparsity.stackedMatrix
          (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D)).rank).factorial *
          H ^ (OrbitSparsity.stackedMatrix
            (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D)).rank) ∧
      (∀ i : n, (z i).natAbs ≤ (Fintype.card n - 1).factorial * H ^ (Fintype.card n - 1)) ∧
      (∀ i : n, (z i).natAbs ≤ (Fintype.card n).factorial * (max 1 H) ^ Fintype.card n) ∧
      (c ⬝ᵥ z).natAbs ≤
        (Set.ncard (Function.support z)).factorial * H ^ Set.ncard (Function.support z) := by
  obtain ⟨x₀, _, hx₀_ker, hx₀_cone, _, hx₀_neg, _, _, _, _, _⟩ :=
    RationalFarkas.exists_sparse_violation_certificate
      (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntVec c) (FarkasHeight.castIntMatrix D)
      hfail
  obtain ⟨z, hz_cert, hz_ker, hz_cone, hz_dot, _, hcard_pos, hcard_act, hcard_stack,
    hcard_add, hcard_rk_k, hcard_m_k, hcard_n, hz_r, hz_act, hz_stack, hz_n1, hz_n, hdot_b⟩ :=
    exists_bounded_violation_certificate_of_witness A c D H hA hc hD x₀ hx₀_ker hx₀_cone hx₀_neg
  exact ⟨z, hz_cert, hz_ker, hz_cone, hz_dot, hcard_pos, hcard_act, hcard_stack,
    hcard_add, hcard_rk_k, hcard_m_k, hcard_n, hz_r, hz_act, hz_stack, hz_n1, hz_n, hdot_b⟩

/-- A real violation witness for integer data of magnitude at most `H` gives a sparse integer vector `z`.
Each coordinate of `z` has absolute value at most `(r - 1)! * H^(r - 1)` for support size `r`. -/
theorem exists_bounded_violation_certificate_of_real_witness
    [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℤ) (c : n → ℤ) (D : Matrix n k ℤ) (H : ℕ)
    (hA : ∀ a i, |A a i| ≤ (H : ℤ))
    (hc : ∀ i, |c i| ≤ (H : ℤ))
    (hD : ∀ i j, |D i j| ≤ (H : ℤ))
    (xR : n → ℝ)
    (hxR_ker : RationalOrbit.castMatrix (FarkasHeight.castIntMatrix A) *ᵥ xR = 0)
    (hxR_cone : ∀ j : k, 0 ≤ ((RationalOrbit.castMatrix (FarkasHeight.castIntMatrix D))ᵀ *ᵥ xR) j)
    (hxR_neg : RationalOrbit.castVec (FarkasHeight.castIntVec c) ⬝ᵥ xR < 0) :
    ∃ z : n → ℤ,
      RationalFarkas.checkViolation
        (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntVec c) (FarkasHeight.castIntMatrix D)
        (FarkasHeight.castIntVec z) = true ∧
      A *ᵥ z = 0 ∧
      (∀ j : k, 0 ≤ (Dᵀ *ᵥ z) j) ∧
      c ⬝ᵥ z ≤ -1 ∧
      1 ≤ Set.ncard (Function.support z) ∧
      Set.ncard (Function.support z) ≤
        (OrbitSparsity.activeStackedMatrix
          (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D)
          {j : k | (Dᵀ *ᵥ z) j = 0}).rank + 1 ∧
      Set.ncard (Function.support z) ≤
        (OrbitSparsity.stackedMatrix
          (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D)).rank + 1 ∧
      Set.ncard (Function.support z) ≤
        (FarkasHeight.castIntMatrix A).rank + (FarkasHeight.castIntMatrix D).rank + 1 ∧
      Set.ncard (Function.support z) ≤ (FarkasHeight.castIntMatrix A).rank + Fintype.card k + 1 ∧
      Set.ncard (Function.support z) ≤ Fintype.card m + Fintype.card k + 1 ∧
      Set.ncard (Function.support z) ≤ Fintype.card n ∧
      (∀ i : n, (z i).natAbs ≤
        (Set.ncard (Function.support z) - 1).factorial *
          H ^ (Set.ncard (Function.support z) - 1)) ∧
      (∀ i : n, (z i).natAbs ≤
        ((OrbitSparsity.activeStackedMatrix
          (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D)
          {j : k | (Dᵀ *ᵥ z) j = 0}).rank).factorial *
          H ^ (OrbitSparsity.activeStackedMatrix
            (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D)
            {j : k | (Dᵀ *ᵥ z) j = 0}).rank) ∧
      (∀ i : n, (z i).natAbs ≤
        ((OrbitSparsity.stackedMatrix
          (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D)).rank).factorial *
          H ^ (OrbitSparsity.stackedMatrix
            (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D)).rank) ∧
      (∀ i : n, (z i).natAbs ≤ (Fintype.card n - 1).factorial * H ^ (Fintype.card n - 1)) ∧
      (∀ i : n, (z i).natAbs ≤ (Fintype.card n).factorial * (max 1 H) ^ Fintype.card n) ∧
      (c ⬝ᵥ z).natAbs ≤
        (Set.ncard (Function.support z)).factorial * H ^ Set.ncard (Function.support z) := by
  have hfail : ¬ RationalFarkas.RealImplies
      (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntVec c) (FarkasHeight.castIntMatrix D) :=
    fun himp => not_lt_of_ge (himp xR hxR_ker hxR_cone) hxR_neg
  exact exists_bounded_violation_certificate A c D H hA hc hD hfail

/-- For integer data of magnitude at most `H`, a real implication fails if and only if an integer witness exists.
The witness has sparse support and coordinates of absolute value at most `(n - 1)! * H^(n - 1)`. -/
theorem not_realImplies_iff_bounded_violation_certificate
    [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℤ) (c : n → ℤ) (D : Matrix n k ℤ) (H : ℕ)
    (hA : ∀ a i, |A a i| ≤ (H : ℤ))
    (hc : ∀ i, |c i| ≤ (H : ℤ))
    (hD : ∀ i j, |D i j| ≤ (H : ℤ)) :
    ¬ RationalFarkas.RealImplies
        (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntVec c)
        (FarkasHeight.castIntMatrix D) ↔
      ∃ z : n → ℤ,
        RationalFarkas.checkViolation
          (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntVec c) (FarkasHeight.castIntMatrix D)
          (FarkasHeight.castIntVec z) = true ∧
        A *ᵥ z = 0 ∧
        (∀ j : k, 0 ≤ (Dᵀ *ᵥ z) j) ∧
        c ⬝ᵥ z ≤ -1 ∧
        Set.ncard (Function.support z) ≤
          (OrbitSparsity.activeStackedMatrix
            (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D)
            {j : k | (Dᵀ *ᵥ z) j = 0}).rank + 1 ∧
        Set.ncard (Function.support z) ≤ Fintype.card n ∧
        (∀ i : n, (z i).natAbs ≤ (Fintype.card n - 1).factorial * H ^ (Fintype.card n - 1)) ∧
        (∀ i : n, (z i).natAbs ≤ (Fintype.card n).factorial * (max 1 H) ^ Fintype.card n) := by
  constructor
  · intro hfail
    obtain ⟨z, hz_cert, hz_ker, hz_cone, hz_dot, _, hcard_act, _, _, _, _, hcard_n,
      _, _, _, hz_n1, hz_n, _⟩ :=
      exists_bounded_violation_certificate A c D H hA hc hD hfail
    exact ⟨z, hz_cert, hz_ker, hz_cone, hz_dot, hcard_act, hcard_n, hz_n1, hz_n⟩
  · rintro ⟨z, hz_cert, _, _, _, _, _, _, _⟩
    exact RationalFarkas.checkViolation_sound _ _ _ _ hz_cert

end IntegralViolationHeight

section TwoSidedCertificateBound

variable {m n k : Type*}

/-- The integer height bound `r! * (max 1 H)^r` for rank or dimension `r` and entry bound `H`. -/
def certificateBound (r H : ℕ) : ℕ :=
  r.factorial * (max 1 H) ^ r

/-- The positive denominator and the absolute values of all numerators are at most `B`.
An integer counterexample uses no denominator. -/
def BoundedCertificate (B : ℕ) : RationalFarkas.Certificate m n k → Prop
  | .implies y w =>
      ∃ (b : ℕ) (q : m → ℤ) (p : k → ℕ),
        0 < b ∧
        b ≤ B ∧
        (∀ a : m, (q a).natAbs ≤ B) ∧
        (∀ j : k, p j ≤ B) ∧
        (∀ a : m, y a = (q a : ℚ) / (b : ℚ)) ∧
        (∀ j : k, w j = (p j : ℚ) / (b : ℚ))
  | .violates x =>
      ∃ z : n → ℤ,
        x = FarkasHeight.castIntVec z ∧
        (∀ i : n, (z i).natAbs ≤ B)

/-- A larger bound accepts the same certificate. -/
theorem BoundedCertificate.mono {B₁ B₂ : ℕ} {cert : RationalFarkas.Certificate m n k}
    (hB : B₁ ≤ B₂) (hcert : BoundedCertificate B₁ cert) :
    BoundedCertificate B₂ cert := by
  cases cert with
  | implies y w =>
    rcases hcert with ⟨b, q, p, hb_pos, hb, hq, hp, hy, hw⟩
    exact ⟨b, q, p, hb_pos, hb.trans hB, fun a => (hq a).trans hB, fun j => (hp j).trans hB,
      hy, hw⟩
  | violates x =>
    rcases hcert with ⟨z, rfl, hz⟩
    exact ⟨z, rfl, fun i => (hz i).trans hB⟩

/-- Two-sided height dichotomy for integer data of magnitude at most `H`.
A valid implication has a sparse rational proof with one positive denominator.
An invalid implication has a sparse integer counterexample. -/
theorem bounded_farkas_dichotomy
    [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℤ) (c : n → ℤ) (D : Matrix n k ℤ) (H : ℕ)
    (hA : ∀ a i, |A a i| ≤ (H : ℤ))
    (hc : ∀ i, |c i| ≤ (H : ℤ))
    (hD : ∀ i j, |D i j| ≤ (H : ℤ)) :
    (RationalFarkas.RealImplies
        (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntVec c)
        (FarkasHeight.castIntMatrix D) ∧
      ∃ (b : ℕ) (q : m → ℤ) (p : k → ℕ) (y : m → ℚ) (w : k → ℚ),
        0 < b ∧
        (∀ a : m, y a = (q a : ℚ) / (b : ℚ)) ∧
        (∀ j : k, w j = (p j : ℚ) / (b : ℚ)) ∧
        RationalFarkas.checkCertificate
          (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntVec c) (FarkasHeight.castIntMatrix D)
          (.implies y w) = true ∧
        BoundedCertificate
          (certificateBound
            (OrbitSparsity.stackedMatrix
              (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D)).rank H)
          (.implies y w : RationalFarkas.Certificate m n k) ∧
        BoundedCertificate (certificateBound (Fintype.card n) H)
          (.implies y w : RationalFarkas.Certificate m n k) ∧
        Set.ncard (Function.support w) ≤
          (OrbitSparsity.stackedMatrix
            (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D)).rank -
            (FarkasHeight.castIntMatrix A).rank ∧
        Set.ncard (Function.support w) ≤ (FarkasHeight.castIntMatrix D).rank ∧
        Set.ncard (Function.support y) + Set.ncard (Function.support w) ≤
          (OrbitSparsity.stackedMatrix
            (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D)).rank ∧
        Set.ncard (Function.support y) + Set.ncard (Function.support w) ≤ Fintype.card n ∧
        b ≤ (Set.ncard (Function.support y) + Set.ncard (Function.support w)).factorial *
          H ^ (Set.ncard (Function.support y) + Set.ncard (Function.support w)) ∧
        (∀ a : m, (q a).natAbs ≤
          (Set.ncard (Function.support y) + Set.ncard (Function.support w)).factorial *
            H ^ (Set.ncard (Function.support y) + Set.ncard (Function.support w))) ∧
        (∀ j : k, p j ≤
          (Set.ncard (Function.support y) + Set.ncard (Function.support w)).factorial *
            H ^ (Set.ncard (Function.support y) + Set.ncard (Function.support w)))) ∨
    (¬ RationalFarkas.RealImplies
        (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntVec c)
        (FarkasHeight.castIntMatrix D) ∧
      ∃ z : n → ℤ,
        RationalFarkas.checkCertificate
          (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntVec c) (FarkasHeight.castIntMatrix D)
          (.violates (FarkasHeight.castIntVec z)) = true ∧
        A *ᵥ z = 0 ∧
        (∀ j : k, 0 ≤ (Dᵀ *ᵥ z) j) ∧
        c ⬝ᵥ z ≤ -1 ∧
        BoundedCertificate
          (certificateBound
            (OrbitSparsity.stackedMatrix
              (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D)).rank H)
          (.violates (FarkasHeight.castIntVec z) : RationalFarkas.Certificate m n k) ∧
        BoundedCertificate (certificateBound (Fintype.card n) H)
          (.violates (FarkasHeight.castIntVec z) : RationalFarkas.Certificate m n k) ∧
        1 ≤ Set.ncard (Function.support z) ∧
        Set.ncard (Function.support z) ≤
          (OrbitSparsity.activeStackedMatrix
            (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D)
            {j : k | (Dᵀ *ᵥ z) j = 0}).rank + 1 ∧
        Set.ncard (Function.support z) ≤
          (OrbitSparsity.stackedMatrix
            (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D)).rank + 1 ∧
        Set.ncard (Function.support z) ≤
          (FarkasHeight.castIntMatrix A).rank + (FarkasHeight.castIntMatrix D).rank + 1 ∧
        Set.ncard (Function.support z) ≤
          (FarkasHeight.castIntMatrix A).rank + Fintype.card k + 1 ∧
        Set.ncard (Function.support z) ≤ Fintype.card m + Fintype.card k + 1 ∧
        Set.ncard (Function.support z) ≤ Fintype.card n ∧
        (∀ i : n, (z i).natAbs ≤
          (Set.ncard (Function.support z) - 1).factorial *
            H ^ (Set.ncard (Function.support z) - 1)) ∧
        (∀ i : n, (z i).natAbs ≤ (Fintype.card n - 1).factorial * H ^ (Fintype.card n - 1))) := by
  by_cases himp :
      RationalFarkas.RealImplies
        (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntVec c) (FarkasHeight.castIntMatrix D)
  · left
    obtain ⟨b, q, p, y, w, hb_pos, hy_eq, hw_eq, hcert, _, _, _, hncard_w_proj, hncard_w_rk,
      hsum_stack, hsum_n, hb_r, hq_r, hp_r, hb_n, hq_n, hp_n⟩ :=
      FarkasHeight.exists_bounded_implication_certificate A c D H hA hc hD himp
    have hmono_rk :
        (Set.ncard (Function.support y) + Set.ncard (Function.support w)).factorial *
            H ^ (Set.ncard (Function.support y) + Set.ncard (Function.support w)) ≤
          certificateBound
            (OrbitSparsity.stackedMatrix
              (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D)).rank H :=
      FarkasHeight.factorial_mul_pow_le _ _ H hsum_stack
    have hbd_rk :
        BoundedCertificate
          (certificateBound
            (OrbitSparsity.stackedMatrix
              (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D)).rank H)
          (.implies y w : RationalFarkas.Certificate m n k) :=
      ⟨b, q, p, hb_pos, hb_r.trans hmono_rk, fun a => (hq_r a).trans hmono_rk,
        fun j => (hp_r j).trans hmono_rk, hy_eq, hw_eq⟩
    have hbd_n :
        BoundedCertificate (certificateBound (Fintype.card n) H)
          (.implies y w : RationalFarkas.Certificate m n k) :=
      ⟨b, q, p, hb_pos, hb_n, hq_n, hp_n, hy_eq, hw_eq⟩
    exact ⟨himp, b, q, p, y, w, hb_pos, hy_eq, hw_eq, hcert, hbd_rk, hbd_n,
      hncard_w_proj, hncard_w_rk, hsum_stack, hsum_n, hb_r, hq_r, hp_r⟩
  · right
    obtain ⟨z, hz_cert, hz_ker, hz_cone, hz_dot, hcard_pos, hcard_act, hcard_stack,
      hcard_add, hcard_rk_k, hcard_m_k, hcard_n, hz_r, _, hz_stack, hz_n1, hz_n, _⟩ :=
      exists_bounded_violation_certificate A c D H hA hc hD himp
    have hmono_rk :
        ((OrbitSparsity.stackedMatrix
          (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D)).rank).factorial *
          H ^ (OrbitSparsity.stackedMatrix
            (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D)).rank ≤
          certificateBound
            (OrbitSparsity.stackedMatrix
              (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D)).rank H :=
      FarkasHeight.factorial_mul_pow_le _ _ H le_rfl
    have hbd_rk :
        BoundedCertificate
          (certificateBound
            (OrbitSparsity.stackedMatrix
              (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D)).rank H)
          (.violates (FarkasHeight.castIntVec z) : RationalFarkas.Certificate m n k) :=
      ⟨z, rfl, fun i => (hz_stack i).trans hmono_rk⟩
    have hbd_n :
        BoundedCertificate (certificateBound (Fintype.card n) H)
          (.violates (FarkasHeight.castIntVec z) : RationalFarkas.Certificate m n k) :=
      ⟨z, rfl, hz_n⟩
    exact ⟨himp, z, hz_cert, hz_ker, hz_cone, hz_dot, hbd_rk, hbd_n, hcard_pos, hcard_act,
      hcard_stack, hcard_add, hcard_rk_k, hcard_m_k, hcard_n, hz_r, hz_n1⟩

/-- Each integer problem of magnitude at most `H` has an accepted certificate for `RationalFarkas.checkCertificate`.
Its integer height is at most `ρ! * (max 1 H)^ρ` and at most `n! * (max 1 H)^n`.
Here `ρ` is the rank of the stacked matrix. -/
theorem exists_bounded_checkCertificate
    [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℤ) (c : n → ℤ) (D : Matrix n k ℤ) (H : ℕ)
    (hA : ∀ a i, |A a i| ≤ (H : ℤ))
    (hc : ∀ i, |c i| ≤ (H : ℤ))
    (hD : ∀ i j, |D i j| ≤ (H : ℤ)) :
    ∃ cert : RationalFarkas.Certificate m n k,
      RationalFarkas.checkCertificate
        (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntVec c) (FarkasHeight.castIntMatrix D)
        cert = true ∧
      BoundedCertificate
        (certificateBound
          (OrbitSparsity.stackedMatrix
            (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntMatrix D)).rank H) cert ∧
      BoundedCertificate (certificateBound (Fintype.card n) H) cert ∧
      (match cert with
      | .implies _ _ =>
          RationalFarkas.RealImplies
            (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntVec c)
            (FarkasHeight.castIntMatrix D)
      | .violates _ =>
          ¬ RationalFarkas.RealImplies
            (FarkasHeight.castIntMatrix A) (FarkasHeight.castIntVec c)
            (FarkasHeight.castIntMatrix D)) := by
  rcases bounded_farkas_dichotomy A c D H hA hc hD with
    ⟨himp, _, _, _, y, w, _, _, _, hcert, hbd_rk, hbd_n, _, _, _, _, _, _, _⟩ |
    ⟨hfail, z, hcert, _, _, _, hbd_rk, hbd_n, _, _, _, _, _, _, _, _, _⟩
  · exact ⟨.implies y w, hcert, hbd_rk, hbd_n, himp⟩
  · exact ⟨.violates (FarkasHeight.castIntVec z), hcert, hbd_rk, hbd_n, hfail⟩

end TwoSidedCertificateBound

end ViolationHeight

#print axioms ViolationHeight.factorial_mul_pow_le_of_pos
#print axioms ViolationHeight.abs_cramer_single_le_factorial_mul_pow
#print axioms ViolationHeight.natAbs_cramer_single_le_factorial_mul_pow
#print axioms ViolationHeight.exists_bounded_violation_certificate_of_witness
#print axioms ViolationHeight.exists_bounded_violation_certificate
#print axioms ViolationHeight.exists_bounded_violation_certificate_of_real_witness
#print axioms ViolationHeight.not_realImplies_iff_bounded_violation_certificate
#print axioms ViolationHeight.BoundedCertificate.mono
#print axioms ViolationHeight.bounded_farkas_dichotomy
#print axioms ViolationHeight.exists_bounded_checkCertificate
