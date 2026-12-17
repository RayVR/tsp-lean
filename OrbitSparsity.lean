import Mathlib.Data.Matrix.Rank
import RationalCone

open scoped BigOperators Matrix

namespace OrbitSparsity

section StackedRank

variable {m n k R : Type*}

/-- Put the rows of `A` above the rows of `Dᵀ`. -/
def stackedMatrix (A : Matrix m n R) (D : Matrix n k R) : Matrix (m ⊕ k) n R :=
  Matrix.of (Sum.elim A Dᵀ)

/-- Put the rows of `A` above the rows of `Dᵀ` for the indices in `J`. -/
def activeStackedMatrix (A : Matrix m n R) (D : Matrix n k R) (J : Set k) :
    Matrix (m ⊕ J) n R :=
  stackedMatrix A (D.submatrix id Subtype.val)

private lemma stackedMatrix_mulVec_inl [Fintype n] [NonUnitalNonAssocSemiring R]
    (A : Matrix m n R) (D : Matrix n k R) (v : n → R) (a : m) :
    (stackedMatrix A D *ᵥ v) (Sum.inl a) = (A *ᵥ v) a := rfl

private lemma stackedMatrix_mulVec_inr [Fintype n] [NonUnitalNonAssocSemiring R]
    (A : Matrix m n R) (D : Matrix n k R) (v : n → R) (j : k) :
    (stackedMatrix A D *ᵥ v) (Sum.inr j) = (Dᵀ *ᵥ v) j := rfl

private lemma stackedMatrix_mulVec_eq_zero_iff [Fintype n] [NonUnitalNonAssocSemiring R]
    (A : Matrix m n R) (D : Matrix n k R) (v : n → R) :
    stackedMatrix A D *ᵥ v = 0 ↔ A *ᵥ v = 0 ∧ Dᵀ *ᵥ v = 0 := by
  constructor
  · intro h
    constructor
    · funext a
      exact congrFun h (Sum.inl a)
    · funext j
      exact congrFun h (Sum.inr j)
  · rintro ⟨hA, hD⟩
    funext r
    rcases r with a | j
    · exact congrFun hA a
    · exact congrFun hD j

/-- A row submatrix has rank less than or equal to the rank of the full matrix. -/
theorem rank_submatrix_rows_le {r r₀ : Type*} [Fintype n] [Field R]
    (M : Matrix r n R) (f : r₀ → r) :
    (M.submatrix f id).rank ≤ M.rank := by
  have hcomp :
      (M.submatrix f id).mulVecLin = (LinearMap.funLeft R R f).comp M.mulVecLin := by
    ext v a
    simp [Matrix.mulVec, dotProduct]
  rw [Matrix.rank, Matrix.rank, hcomp, LinearMap.range_comp]
  exact Submodule.finrank_map_le (LinearMap.funLeft R R f) (LinearMap.range M.mulVecLin)

/-- The active stacked matrix has rank less than or equal to the rank of the full stacked matrix. -/
theorem rank_activeStackedMatrix_le [Fintype n] [Field R]
    (A : Matrix m n R) (D : Matrix n k R) (J : Set k) :
    (activeStackedMatrix A D J).rank ≤ (stackedMatrix A D).rank := by
  have hsub :
      activeStackedMatrix A D J =
        (stackedMatrix A D).submatrix (Sum.map id Subtype.val) id := by
    ext r i
    rcases r with a | ⟨j, hj⟩ <;> rfl
  rw [hsub]
  exact rank_submatrix_rows_le (stackedMatrix A D) (Sum.map id Subtype.val)

private def submoduleProdEquiv {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    [Field R] [Module R M₁] [Module R M₂]
    (p : Submodule R M₁) (q : Submodule R M₂) :
    (↥p × ↥q) ≃ₗ[R] ↥(p.prod q) where
  toFun x := ⟨(x.1.1, x.2.1), ⟨x.1.2, x.2.2⟩⟩
  invFun y := (⟨y.1.1, y.2.1⟩, ⟨y.1.2, y.2.2⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The rank of the stacked matrix is less than or equal to the sum of the ranks of `A` and `D`. -/
theorem rank_stackedMatrix_le_add_rank [Fintype m] [Fintype n] [Fintype k] [Field R]
    (A : Matrix m n R) (D : Matrix n k R) :
    (stackedMatrix A D).rank ≤ A.rank + D.rank := by
  let e : (m ⊕ k → R) ≃ₗ[R] (m → R) × (k → R) :=
    LinearEquiv.sumArrowLequivProdArrow m k R R
  have hmap_le :
      Submodule.map e.toLinearMap (LinearMap.range (stackedMatrix A D).mulVecLin) ≤
        (LinearMap.range A.mulVecLin).prod (LinearMap.range Dᵀ.mulVecLin) := by
    rintro ⟨u, v⟩ ⟨w, ⟨x, rfl⟩, hwx⟩
    have hu : u = A *ᵥ x := by
      have h1 := congrArg Prod.fst hwx
      simpa [e, stackedMatrix_mulVec_inl] using h1.symm
    have hv : v = Dᵀ *ᵥ x := by
      have h2 := congrArg Prod.snd hwx
      simpa [e, stackedMatrix_mulVec_inr] using h2.symm
    exact ⟨⟨x, hu.symm⟩, ⟨x, hv.symm⟩⟩
  have h1 :
      (stackedMatrix A D).rank =
        Module.finrank R
          ↥(Submodule.map e.toLinearMap (LinearMap.range (stackedMatrix A D).mulVecLin)) := by
    rw [Matrix.rank, LinearEquiv.finrank_map_eq]
  have h2 :
      Module.finrank R
          ↥((LinearMap.range A.mulVecLin).prod (LinearMap.range Dᵀ.mulVecLin)) =
        A.rank + D.rank := by
    rw [← LinearEquiv.finrank_eq (submoduleProdEquiv (LinearMap.range A.mulVecLin)
        (LinearMap.range Dᵀ.mulVecLin)),
      Module.finrank_prod, ← Matrix.rank, ← Matrix.rank, Matrix.rank_transpose]
  rw [h1, ← h2]
  exact Submodule.finrank_mono hmap_le

/-- The rank of the stacked matrix is less than or equal to `A.rank + Fintype.card k`. -/
theorem rank_stackedMatrix_le_rank_add_card [Fintype m] [Fintype n] [Fintype k] [Field R]
    (A : Matrix m n R) (D : Matrix n k R) :
    (stackedMatrix A D).rank ≤ A.rank + Fintype.card k :=
  (rank_stackedMatrix_le_add_rank A D).trans (Nat.add_le_add_left (Matrix.rank_le_card_width D) _)

/-- The rank of the stacked matrix is less than or equal to `Fintype.card m + Fintype.card k`. -/
theorem rank_stackedMatrix_le_card_add_card [Fintype m] [Fintype n] [Fintype k] [Field R]
    (A : Matrix m n R) (D : Matrix n k R) :
    (stackedMatrix A D).rank ≤ Fintype.card m + Fintype.card k :=
  (rank_stackedMatrix_le_rank_add_card A D).trans
    (Nat.add_le_add_right (Matrix.rank_le_card_height A) _)

private lemma exists_ratLinearMap_apply_eq_one {x : ℝ} (hx : x ≠ 0) :
    ∃ φ : ℝ →ₗ[ℚ] ℚ, φ x = 1 := by
  let f : ℚ →ₗ[ℚ] ℝ := LinearMap.toSpanSingleton ℚ ℝ x
  have hf_inj : Function.Injective f := by
    intro q₁ q₂ h
    have h' : (q₁ : ℝ) * x = (q₂ : ℝ) * x := by
      simpa [f, Rat.smul_def] using h
    exact Rat.cast_injective (mul_right_cancel₀ hx h')
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective f (LinearMap.ker_eq_bot.mpr hf_inj)
  refine ⟨φ, ?_⟩
  have h1 := LinearMap.congr_fun hφ (1 : ℚ)
  simpa [f] using h1

private lemma castVec_mulVec {α β : Type*} [Fintype β]
    (M : Matrix α β ℚ) (v : β → ℚ) :
    RationalOrbit.castVec (M *ᵥ v) = RationalOrbit.castMatrix M *ᵥ RationalOrbit.castVec v := by
  funext a
  simp [RationalOrbit.castVec, RationalOrbit.castMatrix, Matrix.mulVec, dotProduct]

/-- The real rank of a cast rational matrix is equal to its rational rank. -/
theorem rank_castMatrix {r : Type*} [Fintype r] [Fintype n] (M : Matrix r n ℚ) :
    (RationalOrbit.castMatrix M).rank = M.rank := by
  classical
  let VQ : Submodule ℚ (r → ℚ) := LinearMap.range M.mulVecLin
  let VR : Submodule ℝ (r → ℝ) := LinearMap.range (RationalOrbit.castMatrix M).mulVecLin
  let b : Basis (Fin (Module.finrank ℚ VQ)) ℚ VQ := Module.finBasis ℚ VQ
  let v : Fin (Module.finrank ℚ VQ) → (r → ℚ) := fun t => (b t : r → ℚ)
  let vR : Fin (Module.finrank ℚ VQ) → (r → ℝ) := fun t => RationalOrbit.castVec (v t)
  have hle : (RationalOrbit.castMatrix M).rank ≤ M.rank := by
    have hsub : VR ≤ Submodule.span ℝ (Set.range vR) := by
      rintro w ⟨x, rfl⟩
      have hx : x = ∑ j : n, x j • (Pi.single j (1 : ℝ) : n → ℝ) := by
        funext j
        simp [Pi.single_apply]
      have hcol :
          ∀ j : n,
            RationalOrbit.castMatrix M *ᵥ (Pi.single j (1 : ℝ) : n → ℝ) ∈
              Submodule.span ℝ (Set.range vR) := by
        intro j
        let colQ : VQ := ⟨M *ᵥ (Pi.single j (1 : ℚ) : n → ℚ), ⟨Pi.single j (1 : ℚ), rfl⟩⟩
        have hrepr :
            M *ᵥ (Pi.single j (1 : ℚ) : n → ℚ) =
              ∑ t : Fin (Module.finrank ℚ VQ), b.repr colQ t • v t := by
          simpa [colQ, v] using congrArg Subtype.val (b.sum_repr colQ).symm
        have hcolR :
            RationalOrbit.castMatrix M *ᵥ (Pi.single j (1 : ℝ) : n → ℝ) =
              ∑ t : Fin (Module.finrank ℚ VQ), ((b.repr colQ t : ℚ) : ℝ) • vR t := by
          have hsingle :
              (Pi.single j (1 : ℝ) : n → ℝ) =
                RationalOrbit.castVec (Pi.single j (1 : ℚ) : n → ℚ) := by
            funext j'
            by_cases hjj : j' = j <;> simp [RationalOrbit.castVec, Pi.single_apply, hjj]
          rw [hsingle, ← castVec_mulVec, hrepr]
          funext a
          simp [RationalOrbit.castVec, vR]
        rw [hcolR]
        refine Submodule.sum_mem _ fun t _ => ?_
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
      have hmul :
          RationalOrbit.castMatrix M *ᵥ x =
            ∑ j : n, x j • (RationalOrbit.castMatrix M *ᵥ (Pi.single j (1 : ℝ) : n → ℝ)) := by
        conv_lhs => rw [hx]
        change (RationalOrbit.castMatrix M).mulVecLin
            (∑ j : n, x j • (Pi.single j (1 : ℝ) : n → ℝ)) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [LinearMap.map_smul]
        rfl
      change RationalOrbit.castMatrix M *ᵥ x ∈ Submodule.span ℝ (Set.range vR)
      rw [hmul]
      refine Submodule.sum_mem _ fun j _ => ?_
      exact Submodule.smul_mem _ _ (hcol j)
    calc
      (RationalOrbit.castMatrix M).rank = Module.finrank ℝ VR := rfl
      _ ≤ Module.finrank ℝ ↥(Submodule.span ℝ (Set.range vR)) := Submodule.finrank_mono hsub
      _ ≤ (Set.range vR).toFinset.card := finrank_span_le_card (Set.range vR)
      _ ≤ Fintype.card (Fin (Module.finrank ℚ VQ)) := by
          have hcard : (Set.range vR).toFinset = Finset.univ.image vR := by
            ext u
            simp
          rw [hcard]
          exact Finset.card_image_le
      _ = M.rank := by simp [Matrix.rank, VQ]
  have hge : M.rank ≤ (RationalOrbit.castMatrix M).rank := by
    have hspan_le : Submodule.span ℝ (Set.range vR) ≤ VR := by
      rw [Submodule.span_le]
      rintro w ⟨t, rfl⟩
      rcases (b t).property with ⟨u, hu⟩
      change M *ᵥ u = (b t : r → ℚ) at hu
      refine ⟨RationalOrbit.castVec u, ?_⟩
      change RationalOrbit.castMatrix M *ᵥ RationalOrbit.castVec u = vR t
      rw [← castVec_mulVec, hu]
    have hli : LinearIndependent ℝ vR := by
      rw [Fintype.linearIndependent_iff]
      intro a ha t₀
      refine Classical.byContradiction fun hne => ?_
      obtain ⟨φ, hφ⟩ := exists_ratLinearMap_apply_eq_one hne
      have hsumQ : ∑ t : Fin (Module.finrank ℚ VQ), φ (a t) • b t = 0 := by
        apply Subtype.ext
        funext i
        have hi := congrFun ha i
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, vR,
          RationalOrbit.castVec] at hi
        have hφi : φ (∑ t : Fin (Module.finrank ℚ VQ), a t * (v t i : ℝ)) = 0 := by
          rw [hi, map_zero]
        rw [map_sum] at hφi
        have hterm :
            ∀ t : Fin (Module.finrank ℚ VQ),
              φ (a t * (v t i : ℝ)) = φ (a t) * v t i := by
          intro t
          have hsmul := φ.map_smul (v t i) (a t)
          rw [Rat.smul_def, smul_eq_mul] at hsmul
          rw [mul_comm, hsmul, mul_comm]
        simp_rw [hterm] at hφi
        simpa [v] using hφi
      have hcoeff0 : φ (a t₀) = 0 := (Fintype.linearIndependent_iff.mp b.linearIndependent)
        (fun t => φ (a t)) hsumQ t₀
      exact one_ne_zero (hφ.symm.trans hcoeff0)
    calc
      M.rank = Fintype.card (Fin (Module.finrank ℚ VQ)) := by simp [Matrix.rank, VQ]
      _ = Module.finrank ℝ ↥(Submodule.span ℝ (Set.range vR)) := (finrank_span_eq_card hli).symm
      _ ≤ Module.finrank ℝ VR := Submodule.finrank_mono hspan_le
      _ = (RationalOrbit.castMatrix M).rank := rfl
  exact le_antisymm hle hge

end StackedRank

section DualReduction

variable {m n k R : Type*}

private def signVec [LinearOrder R] [Ring R] (z : n → R) (i : n) : R :=
  if 0 ≤ z i then 1 else -1

private lemma signVec_mul_self [LinearOrder R] [Ring R] (z : n → R) (i : n) :
    signVec z i * signVec z i = 1 := by
  unfold signVec
  split_ifs <;> simp

private lemma abs_signVec [LinearOrder R] [Ring R] [IsStrictOrderedRing R] (z : n → R) (i : n) :
    |signVec z i| = 1 := by
  unfold signVec
  split_ifs <;> simp

private lemma signVec_mul_eq_abs [LinearOrder R] [Ring R] [IsStrictOrderedRing R]
    (z : n → R) (i : n) :
    signVec z i * z i = |z i| := by
  unfold signVec
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]

private lemma signVec_ne_zero [LinearOrder R] [Ring R] [IsStrictOrderedRing R]
    (z : n → R) (i : n) :
    signVec z i ≠ 0 := by
  unfold signVec
  split_ifs <;> simp

private lemma exists_sign_balanced_kernel_dir
    [Fintype m] [Fintype n] [Fintype k] [DecidableEq n]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (A : Matrix m n R) (D : Matrix n k R) (z : n → R) (J : Set k)
    (hlt : (activeStackedMatrix A D J).rank + 1 < (Finset.univ.filter fun i : n => z i ≠ 0).card) :
    ∃ d : n → R,
      d ≠ 0 ∧
      (∀ i : n, z i = 0 → d i = 0) ∧
      A *ᵥ d = 0 ∧
      (∀ j ∈ J, (Dᵀ *ᵥ d) j = 0) ∧
      (∑ i ∈ Finset.univ.filter fun i : n => z i ≠ 0, signVec z i * d i = 0) ∧
      (∃ i ∈ Finset.univ.filter fun i : n => z i ≠ 0, signVec z i * d i < 0) ∧
      (∃ i ∈ Finset.univ.filter fun i : n => z i ≠ 0, 0 < signVec z i * d i) := by
  classical
  let S : Finset n := Finset.univ.filter fun i : n => z i ≠ 0
  let M : Matrix (m ⊕ J) n R := activeStackedMatrix A D J
  let extVec : ({i : n // i ∈ S} → R) →ₗ[R] (n → R) :=
    { toFun := fun u i => if h : i ∈ S then u ⟨i, h⟩ else 0
      map_add' := fun u v => by
        funext i
        by_cases h : i ∈ S <;> simp [h]
      map_smul' := fun r u => by
        funext i
        by_cases h : i ∈ S <;> simp [h] }
  let signLin : ({i : n // i ∈ S} → R) →ₗ[R] R :=
    { toFun := fun u => ∑ i : {i : n // i ∈ S}, signVec z i.1 * u i
      map_add' := fun u v => by
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r u => by
        simp [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring }
  let φ : ({i : n // i ∈ S} → R) →ₗ[R] (LinearMap.range M.mulVecLin × R) :=
    (M.mulVecLin.rangeRestrict.comp extVec).prod signLin
  have hfin_dom : Module.finrank R ({i : n // i ∈ S} → R) = S.card := by
    rw [Module.finrank_pi, Fintype.card_coe]
  have hfin_cod : Module.finrank R (LinearMap.range M.mulVecLin × R) = M.rank + 1 := by
    rw [Module.finrank_prod, Module.finrank_self, ← Matrix.rank]
  have hnot_inj : ¬ Function.Injective φ := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [hfin_dom, hfin_cod] at hle
    exact not_lt_of_ge hle hlt
  have hker_ne : LinearMap.ker φ ≠ ⊥ := by
    rwa [ne_eq, LinearMap.ker_eq_bot]
  obtain ⟨u, hu_ker, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let d : n → R := extVec u
  have hd_off : ∀ i : n, z i = 0 → d i = 0 := by
    intro i hi
    have hnot : i ∉ S := by simp [S, hi]
    simp [d, extVec, hnot]
  have hd_ne : d ≠ 0 := by
    intro hd0
    apply hu_ne
    funext ⟨i, hi⟩
    have hdi := congrFun hd0 i
    simpa [d, extVec, hi] using hdi
  have hφu : φ u = 0 := LinearMap.mem_ker.mp hu_ker
  have hMd : M *ᵥ d = 0 := by
    have h1 : (φ u).1 = 0 := congrArg Prod.fst hφu
    exact congrArg Subtype.val h1
  have hAd : A *ᵥ d = 0 := by
    funext a
    exact congrFun hMd (Sum.inl a)
  have hDd : ∀ j ∈ J, (Dᵀ *ᵥ d) j = 0 := by
    intro j hj
    exact congrFun hMd (Sum.inr ⟨j, hj⟩)
  have hsign_sum : ∑ i ∈ S, signVec z i * d i = 0 := by
    have h2 : (φ u).2 = 0 := congrArg Prod.snd hφu
    change ∑ i : {i : n // i ∈ S}, signVec z i.1 * u i = 0 at h2
    rw [← Finset.sum_attach S (fun i => signVec z i * d i)]
    convert h2 using 1
    refine Finset.sum_congr rfl fun ⟨i, hi⟩ _ => ?_
    simp [d, extVec, hi]
  have hex_nz : ∃ i ∈ S, signVec z i * d i ≠ 0 := by
    have hex_d : ∃ i : n, d i ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hd_ne (funext hall)
    rcases hex_d with ⟨i₀, hi₀⟩
    have hi₀_S : i₀ ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hz0
      exact hi₀ (hd_off i₀ hz0)
    exact ⟨i₀, hi₀_S, mul_ne_zero (signVec_ne_zero z i₀) hi₀⟩
  have hex_neg : ∃ i ∈ S, signVec z i * d i < 0 := by
    by_contra hno
    push_neg at hno
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hno).mp hsign_sum
    rcases hex_nz with ⟨i₀, hi₀S, hi₀nz⟩
    exact hi₀nz (hall0 i₀ hi₀S)
  have hex_pos : ∃ i ∈ S, 0 < signVec z i * d i := by
    by_contra hno
    push_neg at hno
    have hneg_sum : ∑ i ∈ S, -(signVec z i * d i) = 0 := by
      rw [Finset.sum_neg_distrib, hsign_sum, neg_zero]
    have hneg_nn : ∀ i ∈ S, 0 ≤ -(signVec z i * d i) := fun i hi => neg_nonneg.mpr (hno i hi)
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hneg_nn).mp hneg_sum
    rcases hex_nz with ⟨i₀, hi₀S, hi₀nz⟩
    exact hi₀nz (neg_eq_zero.mp (hall0 i₀ hi₀S))
  exact ⟨d, hd_ne, hd_off, hAd, hDd, hsign_sum, hex_neg, hex_pos⟩

private lemma step_along_dir
    [Fintype m] [Fintype n] [Fintype k] [DecidableEq n]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (A : Matrix m n R) (D : Matrix n k R) (z d : n → R)
    (hz_ker : A *ᵥ z = 0)
    (hz_cone : ∀ j : k, (Dᵀ *ᵥ z) j ≤ 0)
    (hd_off : ∀ i : n, z i = 0 → d i = 0)
    (hd_ker : A *ᵥ d = 0)
    (hd_act : ∀ j : k, (Dᵀ *ᵥ z) j = 0 → (Dᵀ *ᵥ d) j = 0)
    (hd_sign_sum : ∑ i ∈ Finset.univ.filter fun i : n => z i ≠ 0, signVec z i * d i = 0)
    (hd_neg : ∃ i ∈ Finset.univ.filter fun i : n => z i ≠ 0, signVec z i * d i < 0) :
    ∃ t : R,
      0 < t ∧
      A *ᵥ (z + t • d) = 0 ∧
      (∀ j : k, (Dᵀ *ᵥ (z + t • d)) j ≤ 0) ∧
      (∑ i : n, |(z + t • d) i| = ∑ i : n, |z i|) ∧
      (∀ i : n, z i = 0 → (z + t • d) i = 0) ∧
      (∀ j : k, (Dᵀ *ᵥ z) j = 0 → (Dᵀ *ᵥ (z + t • d)) j = 0) ∧
      ((∃ i : n, z i ≠ 0 ∧ (z + t • d) i = 0) ∨
        (∃ j : k, (Dᵀ *ᵥ z) j < 0 ∧ (Dᵀ *ᵥ (z + t • d)) j = 0)) := by
  classical
  let S : Finset n := Finset.univ.filter fun i : n => z i ≠ 0
  let N : Finset n := S.filter fun i => signVec z i * d i < 0
  have hN_ne : N.Nonempty := by
    rcases hd_neg with ⟨i, hiS, hneg⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨hiS, hneg⟩⟩
  let ratioN : n → R := fun i => |z i| / -(signVec z i * d i)
  have hratioN_pos : ∀ i ∈ N, 0 < ratioN i := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hiS, hneg⟩
    have hzi : z i ≠ 0 := (Finset.mem_filter.mp hiS).2
    exact div_pos (abs_pos.mpr hzi) (neg_pos.mpr hneg)
  let t₁ : R := (N.image ratioN).min' (hN_ne.image ratioN)
  have ht₁_mem : t₁ ∈ N.image ratioN := Finset.min'_mem _ _
  obtain ⟨iStar, hiStar_N, ht₁_eq⟩ := Finset.mem_image.mp ht₁_mem
  have ht₁_pos : 0 < t₁ := by
    rw [← ht₁_eq]
    exact hratioN_pos iStar hiStar_N
  have ht₁_le : ∀ i ∈ N, t₁ ≤ ratioN i := fun i hi =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem ratioN hi)
  let P : Finset k := Finset.univ.filter fun j : k => (Dᵀ *ᵥ z) j < 0 ∧ 0 < (Dᵀ *ᵥ d) j
  let ratioP : k → R := fun j => -(Dᵀ *ᵥ z) j / (Dᵀ *ᵥ d) j
  have hratioP_pos : ∀ j ∈ P, 0 < ratioP j := by
    intro j hj
    rcases (Finset.mem_filter.mp hj).2 with ⟨hDz, hDd⟩
    exact div_pos (neg_pos.mpr hDz) hDd
  have hex_t :
      ∃ t : R,
        0 < t ∧
        t ≤ t₁ ∧
        (∀ j ∈ P, t ≤ ratioP j) ∧
        (t = t₁ ∨ ∃ j ∈ P, t = ratioP j) := by
    by_cases hP : P.Nonempty
    · let t₂ : R := (P.image ratioP).min' (hP.image ratioP)
      have ht₂_mem : t₂ ∈ P.image ratioP := Finset.min'_mem _ _
      obtain ⟨jStar, hjStar_P, ht₂_eq⟩ := Finset.mem_image.mp ht₂_mem
      have ht₂_pos : 0 < t₂ := by
        rw [← ht₂_eq]
        exact hratioP_pos jStar hjStar_P
      have ht₂_le : ∀ j ∈ P, t₂ ≤ ratioP j := fun j hj =>
        Finset.min'_le _ _ (Finset.mem_image_of_mem ratioP hj)
      refine ⟨min t₁ t₂, lt_min ht₁_pos ht₂_pos, min_le_left t₁ t₂,
        fun j hj => (min_le_right t₁ t₂).trans (ht₂_le j hj), ?_⟩
      rcases le_total t₁ t₂ with hle | hle
      · exact Or.inl (min_eq_left hle)
      · exact Or.inr ⟨jStar, hjStar_P, (min_eq_right hle).trans ht₂_eq.symm⟩
    · refine ⟨t₁, ht₁_pos, le_rfl, ?_, Or.inl rfl⟩
      intro j hj
      exact (hP ⟨j, hj⟩).elim
  obtain ⟨t, ht_pos, ht_le_t₁, ht_le_P, ht_case⟩ := hex_t
  let z' : n → R := z + t • d
  have hz'_ker : A *ᵥ z' = 0 := by
    simp [z', Matrix.mulVec_add, Matrix.mulVec_smul, hz_ker, hd_ker]
  have hz'_act : ∀ j : k, (Dᵀ *ᵥ z) j = 0 → (Dᵀ *ᵥ z') j = 0 := by
    intro j hj
    simp [z', Matrix.mulVec_add, Matrix.mulVec_smul, hj, hd_act j hj]
  have hz'_cone : ∀ j : k, (Dᵀ *ᵥ z') j ≤ 0 := by
    intro j
    have hmul : (Dᵀ *ᵥ z') j = (Dᵀ *ᵥ z) j + t * (Dᵀ *ᵥ d) j := by
      simp [z', Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [hmul]
    rcases eq_or_lt_of_le (hz_cone j) with hzero | hlt
    · rw [hzero, hd_act j hzero, mul_zero, add_zero]
    · rcases le_or_gt ((Dᵀ *ᵥ d) j) 0 with hDd_le | hDd_pos
      · have hprod : t * (Dᵀ *ᵥ d) j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hDd_le
        linarith
      · have hjP : j ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨hlt, hDd_pos⟩⟩
        have hle := ht_le_P j hjP
        have hmul_le : t * (Dᵀ *ᵥ d) j ≤ -(Dᵀ *ᵥ z) j := by
          have h := mul_le_mul_of_nonneg_right hle hDd_pos.le
          dsimp only [ratioP] at h
          rwa [div_mul_cancel₀ _ hDd_pos.ne'] at h
        linarith
  have hz'_off : ∀ i : n, z i = 0 → z' i = 0 := by
    intro i hi
    simp [z', hi, hd_off i hi]
  have hsign_nonneg : ∀ i ∈ S, 0 ≤ |z i| + t * (signVec z i * d i) := by
    intro i hiS
    rcases lt_or_ge (signVec z i * d i) 0 with hneg | hnn
    · have hiN : i ∈ N := Finset.mem_filter.mpr ⟨hiS, hneg⟩
      have hle : t ≤ ratioN i := ht_le_t₁.trans (ht₁_le i hiN)
      have hden : 0 < -(signVec z i * d i) := neg_pos.mpr hneg
      have hmul_le : t * -(signVec z i * d i) ≤ |z i| := by
        have h := mul_le_mul_of_nonneg_right hle hden.le
        dsimp only [ratioN] at h
        rwa [div_mul_cancel₀ _ hden.ne'] at h
      linarith
    · have h1 : 0 ≤ |z i| := abs_nonneg _
      have h2 : 0 ≤ t * (signVec z i * d i) := mul_nonneg ht_pos.le hnn
      linarith
  have habs_on_S : ∀ i ∈ S, |z' i| = |z i| + t * (signVec z i * d i) := by
    intro i hiS
    have hprod : signVec z i * z' i = |z i| + t * (signVec z i * d i) := by
      simp only [z', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc
        signVec z i * (z i + t * d i)
            = signVec z i * z i + t * (signVec z i * d i) := by ring
        _ = |z i| + t * (signVec z i * d i) := by rw [signVec_mul_eq_abs]
    calc
      |z' i| = 1 * |z' i| := (one_mul _).symm
      _ = |signVec z i| * |z' i| := by rw [abs_signVec]
      _ = |signVec z i * z' i| := (abs_mul _ _).symm
      _ = signVec z i * z' i := abs_of_nonneg (hprod ▸ hsign_nonneg i hiS)
      _ = |z i| + t * (signVec z i * d i) := hprod
  have hz'_l1 : ∑ i : n, |z' i| = ∑ i : n, |z i| := by
    have h1 : ∑ i : n, |z' i| = ∑ i ∈ S, |z' i| := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
      have hzi : z i = 0 := by simpa [S] using hi
      rw [hz'_off i hzi, abs_zero]
    have h2 : ∑ i : n, |z i| = ∑ i ∈ S, |z i| := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
      have hzi : z i = 0 := by simpa [S] using hi
      rw [hzi, abs_zero]
    rw [h1, h2]
    calc
      ∑ i ∈ S, |z' i| = ∑ i ∈ S, (|z i| + t * (signVec z i * d i)) :=
          Finset.sum_congr rfl fun i hi => habs_on_S i hi
      _ = (∑ i ∈ S, |z i|) + ∑ i ∈ S, t * (signVec z i * d i) := Finset.sum_add_distrib
      _ = (∑ i ∈ S, |z i|) + t * ∑ i ∈ S, signVec z i * d i := by rw [← Finset.mul_sum]
      _ = ∑ i ∈ S, |z i| := by rw [hd_sign_sum, mul_zero, add_zero]
  have hprog :
      (∃ i : n, z i ≠ 0 ∧ z' i = 0) ∨
        (∃ j : k, (Dᵀ *ᵥ z) j < 0 ∧ (Dᵀ *ᵥ z') j = 0) := by
    rcases ht_case with rfl | ⟨jStar, hjStar_P, rfl⟩
    · left
      rcases Finset.mem_filter.mp hiStar_N with ⟨hiStar_S, hneg⟩
      have hzi : z iStar ≠ 0 := (Finset.mem_filter.mp hiStar_S).2
      have hden : 0 < -(signVec z iStar * d iStar) := neg_pos.mpr hneg
      have habs0 : |z' iStar| = 0 := by
        rw [habs_on_S iStar hiStar_S, ← ht₁_eq]
        dsimp only [ratioN]
        have hmul_eq : |z iStar| / -(signVec z iStar * d iStar) *
            -(signVec z iStar * d iStar) = |z iStar| := div_mul_cancel₀ _ hden.ne'
        linarith
      exact ⟨iStar, hzi, abs_eq_zero.mp habs0⟩
    · right
      rcases (Finset.mem_filter.mp hjStar_P).2 with ⟨hDz, hDd⟩
      refine ⟨jStar, hDz, ?_⟩
      have hmul : (Dᵀ *ᵥ z') jStar = (Dᵀ *ᵥ z) jStar + ratioP jStar * (Dᵀ *ᵥ d) jStar := by
        simp [z', Matrix.mulVec_add, Matrix.mulVec_smul]
      rw [hmul]
      dsimp only [ratioP]
      rw [div_mul_cancel₀ _ hDd.ne', add_neg_cancel]
  exact ⟨t, ht_pos, hz'_ker, hz'_cone, hz'_l1, hz'_off, hz'_act, hprog⟩

private lemma dotProduct_dir_eq_zero_of_opt
    [Fintype m] [Fintype n] [Fintype k] [DecidableEq n]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (A : Matrix m n R) (c : n → R) (D : Matrix n k R) (z d : n → R)
    (hz_ker : A *ᵥ z = 0)
    (hz_cone : ∀ j : k, (Dᵀ *ᵥ z) j ≤ 0)
    (hz_l1 : ∑ i : n, |z i| ≤ 1)
    (hz_opt : ∀ z' : n → R,
      A *ᵥ z' = 0 → (∀ j : k, (Dᵀ *ᵥ z') j ≤ 0) → (∑ i : n, |z' i| ≤ 1) → c ⬝ᵥ z' ≤ c ⬝ᵥ z)
    (hd_off : ∀ i : n, z i = 0 → d i = 0)
    (hd_ker : A *ᵥ d = 0)
    (hd_act : ∀ j : k, (Dᵀ *ᵥ z) j = 0 → (Dᵀ *ᵥ d) j = 0)
    (hd_sign_sum : ∑ i ∈ Finset.univ.filter fun i : n => z i ≠ 0, signVec z i * d i = 0)
    (hd_neg : ∃ i ∈ Finset.univ.filter fun i : n => z i ≠ 0, signVec z i * d i < 0)
    (hd_pos : ∃ i ∈ Finset.univ.filter fun i : n => z i ≠ 0, 0 < signVec z i * d i) :
    c ⬝ᵥ d = 0 := by
  obtain ⟨t₁, ht₁_pos, hz₁_ker, hz₁_cone, hz₁_l1, _, _, _⟩ :=
    step_along_dir A D z d hz_ker hz_cone hd_off hd_ker hd_act hd_sign_sum hd_neg
  have hneg_off : ∀ i : n, z i = 0 → (-d) i = 0 := fun i hi => by simp [hd_off i hi]
  have hneg_ker : A *ᵥ (-d) = 0 := by rw [Matrix.mulVec_neg, hd_ker, neg_zero]
  have hneg_act : ∀ j : k, (Dᵀ *ᵥ z) j = 0 → (Dᵀ *ᵥ (-d)) j = 0 := fun j hj => by
    rw [Matrix.mulVec_neg, Pi.neg_apply, hd_act j hj, neg_zero]
  have hneg_sign_sum :
      ∑ i ∈ Finset.univ.filter fun i : n => z i ≠ 0, signVec z i * (-d) i = 0 := by
    have hrew :
        (∑ i ∈ Finset.univ.filter fun i : n => z i ≠ 0, signVec z i * (-d) i) =
          -(∑ i ∈ Finset.univ.filter fun i : n => z i ≠ 0, signVec z i * d i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by simp [mul_neg]
    rw [hrew, hd_sign_sum, neg_zero]
  have hneg_neg :
      ∃ i ∈ Finset.univ.filter fun i : n => z i ≠ 0, signVec z i * (-d) i < 0 := by
    rcases hd_pos with ⟨i, hi, hpos⟩
    exact ⟨i, hi, by simpa [mul_neg] using neg_lt_zero.mpr hpos⟩
  obtain ⟨t₂, ht₂_pos, hz₂_ker, hz₂_cone, hz₂_l1, _, _, _⟩ :=
    step_along_dir A D z (-d) hz_ker hz_cone hneg_off hneg_ker hneg_act hneg_sign_sum hneg_neg
  have hle₁ : c ⬝ᵥ (z + t₁ • d) ≤ c ⬝ᵥ z := hz_opt (z + t₁ • d) hz₁_ker hz₁_cone (hz₁_l1.le.trans hz_l1)
  have hle₂ : c ⬝ᵥ (z + t₂ • (-d)) ≤ c ⬝ᵥ z :=
    hz_opt (z + t₂ • (-d)) hz₂_ker hz₂_cone (hz₂_l1.le.trans hz_l1)
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hle₁ hle₂
  rw [dotProduct_neg] at hle₂
  have hcd_le : c ⬝ᵥ d ≤ 0 := by
    have hmul : t₁ * (c ⬝ᵥ d) ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right hmul ht₁_pos
  have hcd_ge : 0 ≤ c ⬝ᵥ d := by
    have hmul : t₂ * -(c ⬝ᵥ d) ≤ 0 := by linarith
    have hneg_le : -(c ⬝ᵥ d) ≤ 0 := nonpos_of_mul_nonpos_right hmul ht₂_pos
    linarith
  exact le_antisymm hcd_le hcd_ge

/-- Each dual optimum gives a sparse dual optimum with the same l1 norm and the same objective value.
It keeps the active cone rows, and its support has a maximum of `activeStackedMatrix.rank + 1` coordinates. -/
theorem exists_sparse_dual_optimum
    [Fintype m] [Fintype n] [Fintype k]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (A : Matrix m n R) (c : n → R) (D : Matrix n k R) (z₀ : n → R)
    (hz₀_ker : A *ᵥ z₀ = 0)
    (hz₀_cone : ∀ j : k, (Dᵀ *ᵥ z₀) j ≤ 0)
    (hz₀_l1 : ∑ i : n, |z₀ i| ≤ 1)
    (hz₀_opt : ∀ z' : n → R,
      A *ᵥ z' = 0 → (∀ j : k, (Dᵀ *ᵥ z') j ≤ 0) → (∑ i : n, |z' i| ≤ 1) → c ⬝ᵥ z' ≤ c ⬝ᵥ z₀) :
    ∃ z : n → R,
      A *ᵥ z = 0 ∧
      (∀ j : k, (Dᵀ *ᵥ z) j ≤ 0) ∧
      (∑ i : n, |z i| = ∑ i : n, |z₀ i|) ∧
      c ⬝ᵥ z = c ⬝ᵥ z₀ ∧
      Function.support z ⊆ Function.support z₀ ∧
      (∀ j : k, (Dᵀ *ᵥ z₀) j = 0 → (Dᵀ *ᵥ z) j = 0) ∧
      Set.ncard (Function.support z) ≤
        (activeStackedMatrix A D {j : k | (Dᵀ *ᵥ z) j = 0}).rank + 1 := by
  classical
  let measure : (n → R) → ℕ := fun z =>
    (Finset.univ.filter fun i : n => z i ≠ 0).card +
      (Fintype.card k - (Finset.univ.filter fun j : k => (Dᵀ *ᵥ z) j = 0).card)
  suffices hmain :
      ∀ N : ℕ, ∀ z : n → R,
        measure z ≤ N →
        A *ᵥ z = 0 →
        (∀ j : k, (Dᵀ *ᵥ z) j ≤ 0) →
        (∑ i : n, |z i| ≤ 1) →
        (∀ z' : n → R,
          A *ᵥ z' = 0 → (∀ j : k, (Dᵀ *ᵥ z') j ≤ 0) → (∑ i : n, |z' i| ≤ 1) → c ⬝ᵥ z' ≤ c ⬝ᵥ z) →
        ∃ z' : n → R,
          A *ᵥ z' = 0 ∧
          (∀ j : k, (Dᵀ *ᵥ z') j ≤ 0) ∧
          (∑ i : n, |z' i| = ∑ i : n, |z i|) ∧
          c ⬝ᵥ z' = c ⬝ᵥ z ∧
          Function.support z' ⊆ Function.support z ∧
          (∀ j : k, (Dᵀ *ᵥ z) j = 0 → (Dᵀ *ᵥ z') j = 0) ∧
          Set.ncard (Function.support z') ≤
            (activeStackedMatrix A D {j : k | (Dᵀ *ᵥ z') j = 0}).rank + 1 by
    exact hmain (measure z₀) z₀ le_rfl hz₀_ker hz₀_cone hz₀_l1 hz₀_opt
  intro N
  induction N with
  | zero =>
    intro z hmeas hz_ker hz_cone _ _
    have hsupp0 : (Finset.univ.filter fun i : n => z i ≠ 0).card = 0 := by
      dsimp only [measure] at hmeas
      omega
    have hncard0 : Set.ncard (Function.support z) = 0 := by
      have hset : Function.support z = ↑(Finset.univ.filter fun i : n => z i ≠ 0) := by
        ext i
        simp [Function.mem_support]
      rw [hset, Set.ncard_coe_Finset, hsupp0]
    exact ⟨z, hz_ker, hz_cone, rfl, rfl, subset_rfl, fun _ h => h, by omega⟩
  | succ N ih =>
    intro z hmeas hz_ker hz_cone hz_l1 hz_opt
    let S : Finset n := Finset.univ.filter fun i : n => z i ≠ 0
    let J : Set k := {j : k | (Dᵀ *ᵥ z) j = 0}
    by_cases hbound : S.card ≤ (activeStackedMatrix A D J).rank + 1
    · have hncard : Set.ncard (Function.support z) = S.card := by
        have hset : Function.support z = (S : Set n) := by
          ext i
          simp [S, Function.mem_support]
        rw [hset, Set.ncard_coe_Finset]
      exact ⟨z, hz_ker, hz_cone, rfl, rfl, subset_rfl, fun _ h => h, hncard.symm ▸ hbound⟩
    · have hlt : (activeStackedMatrix A D J).rank + 1 < S.card := Nat.lt_of_not_ge hbound
      obtain ⟨d, _, hd_off, hd_ker, hd_actJ, hd_sign_sum, hd_neg, hd_pos⟩ :=
        exists_sign_balanced_kernel_dir A D z J hlt
      have hd_act : ∀ j : k, (Dᵀ *ᵥ z) j = 0 → (Dᵀ *ᵥ d) j = 0 := fun j hj => hd_actJ j hj
      have hcd0 : c ⬝ᵥ d = 0 :=
        dotProduct_dir_eq_zero_of_opt A c D z d hz_ker hz_cone hz_l1 hz_opt
          hd_off hd_ker hd_act hd_sign_sum hd_neg hd_pos
      obtain ⟨t, _, hz₁_ker, hz₁_cone, hz₁_l1, hz₁_off, hz₁_act, hprog⟩ :=
        step_along_dir A D z d hz_ker hz_cone hd_off hd_ker hd_act hd_sign_sum hd_neg
      let z₁ : n → R := z + t • d
      have hz₁_obj : c ⬝ᵥ z₁ = c ⬝ᵥ z := by
        simp [z₁, dotProduct_add, dotProduct_smul, smul_eq_mul, hcd0]
      have hz₁_opt : ∀ z' : n → R,
          A *ᵥ z' = 0 → (∀ j : k, (Dᵀ *ᵥ z') j ≤ 0) → (∑ i : n, |z' i| ≤ 1) →
            c ⬝ᵥ z' ≤ c ⬝ᵥ z₁ := by
        intro z' h1 h2 h3
        rw [hz₁_obj]
        exact hz_opt z' h1 h2 h3
      have hsupp_sub :
          (Finset.univ.filter fun i : n => z₁ i ≠ 0) ⊆ S := by
        intro i hi
        have hzi₁ : z₁ i ≠ 0 := (Finset.mem_filter.mp hi).2
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        intro hz0
        exact hzi₁ (hz₁_off i hz0)
      have hact_sub :
          (Finset.univ.filter fun j : k => (Dᵀ *ᵥ z) j = 0) ⊆
            (Finset.univ.filter fun j : k => (Dᵀ *ᵥ z₁) j = 0) := by
        intro j hj
        have hzj : (Dᵀ *ᵥ z) j = 0 := (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hz₁_act j hzj⟩
      have hsupp_le : (Finset.univ.filter fun i : n => z₁ i ≠ 0).card ≤ S.card :=
        Finset.card_le_card hsupp_sub
      have hact_le :
          (Finset.univ.filter fun j : k => (Dᵀ *ᵥ z) j = 0).card ≤
            (Finset.univ.filter fun j : k => (Dᵀ *ᵥ z₁) j = 0).card :=
        Finset.card_le_card hact_sub
      have hact_card_le :
          (Finset.univ.filter fun j : k => (Dᵀ *ᵥ z₁) j = 0).card ≤ Fintype.card k :=
        (Finset.card_filter_le _ _).trans (by simp)
      have hmeas_lt : measure z₁ < measure z := by
        dsimp only [measure]
        rcases hprog with ⟨i₀, hi₀_nz, hi₀_zero⟩ | ⟨j₀, hj₀_lt, hj₀_zero⟩
        · have hssub : (Finset.univ.filter fun i : n => z₁ i ≠ 0) ⊂ S := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨hsupp_sub, fun heq => ?_⟩
            have hmem : i₀ ∈ Finset.univ.filter fun i : n => z₁ i ≠ 0 := by
              rw [heq]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_nz⟩
            exact (Finset.mem_filter.mp hmem).2 hi₀_zero
          have hcard_lt : (Finset.univ.filter fun i : n => z₁ i ≠ 0).card < S.card :=
            Finset.card_lt_card hssub
          dsimp only [S] at hcard_lt hsupp_le
          omega
        · have hssub :
              (Finset.univ.filter fun j : k => (Dᵀ *ᵥ z) j = 0) ⊂
                (Finset.univ.filter fun j : k => (Dᵀ *ᵥ z₁) j = 0) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨hact_sub, fun heq => ?_⟩
            have hmem : j₀ ∈ Finset.univ.filter fun j : k => (Dᵀ *ᵥ z) j = 0 := by
              rw [heq]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀_zero⟩
            exact hj₀_lt.ne (Finset.mem_filter.mp hmem).2
          have hcard_lt :
              (Finset.univ.filter fun j : k => (Dᵀ *ᵥ z) j = 0).card <
                (Finset.univ.filter fun j : k => (Dᵀ *ᵥ z₁) j = 0).card :=
            Finset.card_lt_card hssub
          dsimp only [S] at hsupp_le
          omega
      have hmeas_le : measure z₁ ≤ N := Nat.le_of_lt_succ (lt_of_lt_of_le hmeas_lt hmeas)
      obtain ⟨z', hz'_ker, hz'_cone, hz'_l1, hz'_obj, hz'_supp, hz'_act, hz'_card⟩ :=
        ih z₁ hmeas_le hz₁_ker hz₁_cone (hz₁_l1.le.trans hz_l1) hz₁_opt
      refine ⟨z', hz'_ker, hz'_cone, hz'_l1.trans hz₁_l1, hz'_obj.trans hz₁_obj, ?_, ?_, hz'_card⟩
      · intro i hi
        have hi₁ : i ∈ Function.support z₁ := hz'_supp hi
        intro hz0
        exact hi₁ (hz₁_off i hz0)
      · intro j hj
        exact hz'_act j (hz₁_act j hj)

end DualReduction

section RealSparseMinimax

variable {m n k : Type*}

/-- Each real cone orbit problem has primal and dual witnesses with equal values and complementary slackness.
The support of the dual witness has a maximum of `activeStackedMatrix.rank + 1` coordinates. -/
theorem orbit_cone_sparse_minimax [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (c : n → ℝ) (D : Matrix n k ℝ) :
    ∃ (y : m → ℝ) (w : k → ℝ) (z : n → ℝ),
      (∀ j : k, 0 ≤ w j) ∧
      A *ᵥ z = 0 ∧
      (∀ j : k, (Dᵀ *ᵥ z) j ≤ 0) ∧
      (∑ i : n, |z i| ≤ 1) ∧
      ‖EqualityOrbit.reweight A c y - D *ᵥ w‖ = c ⬝ᵥ z ∧
      (∀ (y' : m → ℝ) (w' : k → ℝ), (∀ j : k, 0 ≤ w' j) →
        ‖EqualityOrbit.reweight A c y - D *ᵥ w‖ ≤
          ‖EqualityOrbit.reweight A c y' - D *ᵥ w'‖) ∧
      (∀ z' : n → ℝ, A *ᵥ z' = 0 → (∀ j : k, (Dᵀ *ᵥ z') j ≤ 0) → (∑ i : n, |z' i| ≤ 1) →
        c ⬝ᵥ z' ≤ c ⬝ᵥ z) ∧
      (∀ j : k, 0 < w j → (Dᵀ *ᵥ z) j = 0) ∧
      Set.ncard (Function.support z) ≤
        (activeStackedMatrix A D {j : k | (Dᵀ *ᵥ z) j = 0}).rank + 1 ∧
      Set.ncard (Function.support z) ≤ (stackedMatrix A D).rank + 1 ∧
      Set.ncard (Function.support z) ≤ A.rank + D.rank + 1 ∧
      Set.ncard (Function.support z) ≤ A.rank + Fintype.card k + 1 ∧
      Set.ncard (Function.support z) ≤ Fintype.card m + Fintype.card k + 1 := by
  obtain ⟨y, w, z₀, hw, hz₀_ker, hz₀_cone, hz₀_l1, heq₀, hmin, hmax₀, hcomp₀⟩ :=
    OrbitCone.orbit_cone_minimax A c D
  obtain ⟨z, hz_ker, hz_cone, hz_l1_eq, hz_obj, _, hz_act, hcard_act⟩ :=
    exists_sparse_dual_optimum A c D z₀ hz₀_ker hz₀_cone hz₀_l1 hmax₀
  have hz_l1 : ∑ i : n, |z i| ≤ 1 := hz_l1_eq.le.trans hz₀_l1
  have heq : ‖EqualityOrbit.reweight A c y - D *ᵥ w‖ = c ⬝ᵥ z := heq₀.trans hz_obj.symm
  have hmax : ∀ z' : n → ℝ, A *ᵥ z' = 0 → (∀ j : k, (Dᵀ *ᵥ z') j ≤ 0) →
      (∑ i : n, |z' i| ≤ 1) → c ⬝ᵥ z' ≤ c ⬝ᵥ z := fun z' h1 h2 h3 => by
    rw [hz_obj]
    exact hmax₀ z' h1 h2 h3
  have hcomp : ∀ j : k, 0 < w j → (Dᵀ *ᵥ z) j = 0 := fun j hwj =>
    hz_act j (hcomp₀ j hwj)
  have hcard_stack : Set.ncard (Function.support z) ≤ (stackedMatrix A D).rank + 1 :=
    hcard_act.trans (Nat.add_le_add_right (rank_activeStackedMatrix_le A D _) 1)
  have hcard_add : Set.ncard (Function.support z) ≤ A.rank + D.rank + 1 :=
    hcard_stack.trans (Nat.add_le_add_right (rank_stackedMatrix_le_add_rank A D) 1)
  have hcard_rk_k : Set.ncard (Function.support z) ≤ A.rank + Fintype.card k + 1 :=
    hcard_stack.trans (Nat.add_le_add_right (rank_stackedMatrix_le_rank_add_card A D) 1)
  have hcard_m_k : Set.ncard (Function.support z) ≤ Fintype.card m + Fintype.card k + 1 :=
    hcard_stack.trans (Nat.add_le_add_right (rank_stackedMatrix_le_card_add_card A D) 1)
  exact ⟨y, w, z, hw, hz_ker, hz_cone, hz_l1, heq, hmin, hmax, hcomp,
    hcard_act, hcard_stack, hcard_add, hcard_rk_k, hcard_m_k⟩

end RealSparseMinimax

section RationalSparseMinimax

variable {m n k : Type*}

private lemma castMatrix_transpose_eq {α β : Type*} (M : Matrix α β ℚ) :
    RationalOrbit.castMatrix Mᵀ = (RationalOrbit.castMatrix M)ᵀ := by
  ext a b
  rfl

private lemma castMatrix_stackedMatrix (A : Matrix m n ℚ) (D : Matrix n k ℚ) :
    RationalOrbit.castMatrix (stackedMatrix A D) =
      stackedMatrix (RationalOrbit.castMatrix A) (RationalOrbit.castMatrix D) := by
  ext r i
  rcases r with a | j <;> rfl

/-- Each rational cone orbit problem has an accepted rational certificate.
The support of its dual witness has a maximum of `activeStackedMatrix.rank + 1` coordinates. -/
theorem exists_sparse_rational_certificate [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℚ) (c : n → ℚ) (D : Matrix n k ℚ) :
    ∃ (y : m → ℚ) (w : k → ℚ) (z : n → ℚ) (r : ℚ),
      RationalCone.checkCertificate A c D y w z r = true ∧
      Set.ncard (Function.support z) ≤
        (activeStackedMatrix A D {j : k | (Dᵀ *ᵥ z) j = 0}).rank + 1 ∧
      Set.ncard (Function.support z) ≤ (stackedMatrix A D).rank + 1 ∧
      Set.ncard (Function.support z) ≤ A.rank + D.rank + 1 ∧
      Set.ncard (Function.support z) ≤ A.rank + Fintype.card k + 1 ∧
      Set.ncard (Function.support z) ≤ Fintype.card m + Fintype.card k + 1 := by
  obtain ⟨y, w, z₀, r, hcert₀⟩ := RationalCone.exists_rational_certificate A c D
  obtain ⟨hr, hw, hres, hz₀_ker, hz₀_cone, hz₀_l1, hz₀_dot⟩ :=
    (RationalCone.checkCertificate_eq_true_iff A c D y w z₀ r).mp hcert₀
  obtain ⟨_, _, _, _, hmaxR, _, _, _⟩ :=
    RationalCone.certificate_exact_minimax A c D y w z₀ r hcert₀
  have hz₀_opt : ∀ z' : n → ℚ,
      A *ᵥ z' = 0 → (∀ j : k, (Dᵀ *ᵥ z') j ≤ 0) → (∑ i : n, |z' i| ≤ 1) → c ⬝ᵥ z' ≤ c ⬝ᵥ z₀ := by
    intro z' hz'_ker hz'_cone hz'_l1
    have hkerR : RationalOrbit.castMatrix A *ᵥ RationalOrbit.castVec z' = 0 := by
      rw [← castVec_mulVec, hz'_ker]
      funext a
      simp [RationalOrbit.castVec]
    have hconeR : ∀ j : k, ((RationalOrbit.castMatrix D)ᵀ *ᵥ RationalOrbit.castVec z') j ≤ 0 := by
      intro j
      rw [← castMatrix_transpose_eq, ← castVec_mulVec]
      unfold RationalOrbit.castVec
      exact_mod_cast hz'_cone j
    have hl1R : ∑ i : n, |RationalOrbit.castVec z' i| ≤ 1 := by
      have hcast : ((∑ i : n, |z' i| : ℚ) : ℝ) = ∑ i : n, |RationalOrbit.castVec z' i| := by
        simp [RationalOrbit.castVec]
      rw [← hcast]
      exact_mod_cast hz'_l1
    have hleR : RationalOrbit.castVec c ⬝ᵥ RationalOrbit.castVec z' ≤ (r : ℝ) :=
      hmaxR (RationalOrbit.castVec z') hkerR hconeR hl1R
    have hdot_cast : ((c ⬝ᵥ z' : ℚ) : ℝ) = RationalOrbit.castVec c ⬝ᵥ RationalOrbit.castVec z' := by
      simp [RationalOrbit.castVec, dotProduct]
    rw [hz₀_dot]
    have hleQ : ((c ⬝ᵥ z' : ℚ) : ℝ) ≤ (r : ℝ) := by rwa [hdot_cast]
    exact_mod_cast hleQ
  obtain ⟨z, hz_ker, hz_cone, hz_l1_eq, hz_obj, _, _, hcard_act⟩ :=
    exists_sparse_dual_optimum A c D z₀ hz₀_ker hz₀_cone hz₀_l1 hz₀_opt
  have hcert : RationalCone.checkCertificate A c D y w z r = true := by
    rw [RationalCone.checkCertificate_eq_true_iff]
    exact ⟨hr, hw, hres, hz_ker, hz_cone, hz_l1_eq.le.trans hz₀_l1, hz_obj.trans hz₀_dot⟩
  have hcard_stack : Set.ncard (Function.support z) ≤ (stackedMatrix A D).rank + 1 :=
    hcard_act.trans (Nat.add_le_add_right (rank_activeStackedMatrix_le A D _) 1)
  have hcard_add : Set.ncard (Function.support z) ≤ A.rank + D.rank + 1 :=
    hcard_stack.trans (Nat.add_le_add_right (rank_stackedMatrix_le_add_rank A D) 1)
  have hcard_rk_k : Set.ncard (Function.support z) ≤ A.rank + Fintype.card k + 1 :=
    hcard_stack.trans (Nat.add_le_add_right (rank_stackedMatrix_le_rank_add_card A D) 1)
  have hcard_m_k : Set.ncard (Function.support z) ≤ Fintype.card m + Fintype.card k + 1 :=
    hcard_stack.trans (Nat.add_le_add_right (rank_stackedMatrix_le_card_add_card A D) 1)
  exact ⟨y, w, z, r, hcert, hcard_act, hcard_stack, hcard_add, hcard_rk_k, hcard_m_k⟩

/-- Each rational cone orbit problem has an accepted sparse rational certificate for the exact real minimax optimum.
It gives complementary slackness and the real stacked-rank support bounds. -/
theorem rational_cone_sparse_minimax [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℚ) (c : n → ℚ) (D : Matrix n k ℚ) :
    ∃ (y : m → ℚ) (w : k → ℚ) (z : n → ℚ) (r : ℚ),
      RationalCone.checkCertificate A c D y w z r = true ∧
      (∀ j : k, 0 ≤ w j) ∧
      ‖EqualityOrbit.reweight (RationalOrbit.castMatrix A) (RationalOrbit.castVec c)
          (RationalOrbit.castVec y) -
        RationalOrbit.castMatrix D *ᵥ RationalOrbit.castVec w‖ = (r : ℝ) ∧
      RationalOrbit.castVec c ⬝ᵥ RationalOrbit.castVec z = (r : ℝ) ∧
      sInf { v : ℝ | ∃ (y' : m → ℝ) (w' : k → ℝ),
        (∀ j : k, 0 ≤ w' j) ∧
        v = ‖EqualityOrbit.reweight (RationalOrbit.castMatrix A) (RationalOrbit.castVec c) y' -
          RationalOrbit.castMatrix D *ᵥ w'‖ } = (r : ℝ) ∧
      sSup { v : ℝ | ∃ z' : n → ℝ,
        RationalOrbit.castMatrix A *ᵥ z' = 0 ∧
        (∀ j : k, ((RationalOrbit.castMatrix D)ᵀ *ᵥ z') j ≤ 0) ∧
        (∑ i : n, |z' i| ≤ 1) ∧
        v = RationalOrbit.castVec c ⬝ᵥ z' } = (r : ℝ) ∧
      (∀ j : k, 0 < w j → (Dᵀ *ᵥ z) j = 0) ∧
      Set.ncard (Function.support z) ≤
        (activeStackedMatrix A D {j : k | (Dᵀ *ᵥ z) j = 0}).rank + 1 ∧
      Set.ncard (Function.support z) ≤
        (stackedMatrix (RationalOrbit.castMatrix A) (RationalOrbit.castMatrix D)).rank + 1 ∧
      Set.ncard (Function.support z) ≤
        (RationalOrbit.castMatrix A).rank + (RationalOrbit.castMatrix D).rank + 1 ∧
      Set.ncard (Function.support z) ≤
        (RationalOrbit.castMatrix A).rank + Fintype.card k + 1 ∧
      Set.ncard (Function.support z) ≤ Fintype.card m + Fintype.card k + 1 := by
  obtain ⟨y, w, z, r, hcert, hcard_act, hcard_stack, hcard_add, hcard_rk_k, hcard_m_k⟩ :=
    exists_sparse_rational_certificate A c D
  obtain ⟨_, hw, _, _, _, _, _⟩ := (RationalCone.checkCertificate_eq_true_iff A c D y w z r).mp hcert
  obtain ⟨_, hnorm_eq, hdot_eq, _, _, hinf, hsup, hcomp⟩ :=
    RationalCone.certificate_exact_minimax A c D y w z r hcert
  have hstack_eq :
      (stackedMatrix (RationalOrbit.castMatrix A) (RationalOrbit.castMatrix D)).rank =
        (stackedMatrix A D).rank := by
    rw [← castMatrix_stackedMatrix, rank_castMatrix]
  have hA_eq : (RationalOrbit.castMatrix A).rank = A.rank := rank_castMatrix A
  have hD_eq : (RationalOrbit.castMatrix D).rank = D.rank := rank_castMatrix D
  exact ⟨y, w, z, r, hcert, hw, hnorm_eq, hdot_eq, hinf, hsup, hcomp,
    hcard_act, hstack_eq ▸ hcard_stack, hA_eq ▸ hD_eq ▸ hcard_add,
    hA_eq ▸ hcard_rk_k, hcard_m_k⟩

end RationalSparseMinimax

end OrbitSparsity

#print axioms OrbitSparsity.rank_submatrix_rows_le
#print axioms OrbitSparsity.rank_activeStackedMatrix_le
#print axioms OrbitSparsity.rank_stackedMatrix_le_add_rank
#print axioms OrbitSparsity.rank_stackedMatrix_le_rank_add_card
#print axioms OrbitSparsity.rank_stackedMatrix_le_card_add_card
#print axioms OrbitSparsity.rank_castMatrix
#print axioms OrbitSparsity.exists_sparse_dual_optimum
#print axioms OrbitSparsity.orbit_cone_sparse_minimax
#print axioms OrbitSparsity.exists_sparse_rational_certificate
#print axioms OrbitSparsity.rational_cone_sparse_minimax
