import OrbitSparsity

open scoped BigOperators Matrix

namespace RationalFarkas

section PrimalPruning

variable {m n k R : Type*}

/-- The row space of `A` as a submodule of `n → R`. -/
def rowSpace [Fintype m] [Field R] (A : Matrix m n R) : Submodule R (n → R) :=
  LinearMap.range Aᵀ.mulVecLin

private lemma range_stackedMatrix_transpose [Fintype m] [Fintype k] [Field R]
    (A : Matrix m n R) (D : Matrix n k R) :
    LinearMap.range (OrbitSparsity.stackedMatrix A D)ᵀ.mulVecLin =
      rowSpace A ⊔ LinearMap.range D.mulVecLin := by
  ext v
  constructor
  · rintro ⟨u, rfl⟩
    rw [Submodule.mem_sup]
    refine ⟨Aᵀ *ᵥ (u ∘ Sum.inl), ⟨u ∘ Sum.inl, rfl⟩,
      D *ᵥ (u ∘ Sum.inr), ⟨u ∘ Sum.inr, rfl⟩, ?_⟩
    funext i
    simp [OrbitSparsity.stackedMatrix, Matrix.mulVec, Matrix.vecMul, dotProduct,
      Fintype.sum_sum_type, mul_comm]
  · intro hv
    rcases Submodule.mem_sup.mp hv with ⟨v₁, ⟨u₁, rfl⟩, v₂, ⟨u₂, rfl⟩, rfl⟩
    refine ⟨Sum.elim u₁ u₂, ?_⟩
    funext i
    simp [OrbitSparsity.stackedMatrix, Matrix.mulVec, Matrix.vecMul, dotProduct,
      Fintype.sum_sum_type, mul_comm]

/-- The rank of `A` is less than or equal to the rank of the stacked matrix. -/
theorem rank_le_stackedMatrix [Fintype m] [Fintype n] [Fintype k] [Field R]
    (A : Matrix m n R) (D : Matrix n k R) :
    A.rank ≤ (OrbitSparsity.stackedMatrix A D).rank := by
  have hsub : A = (OrbitSparsity.stackedMatrix A D).submatrix Sum.inl id := by
    ext a i
    rfl
  rw [hsub]
  exact OrbitSparsity.rank_submatrix_rows_le (OrbitSparsity.stackedMatrix A D) Sum.inl

/-- The rank of `D` projected modulo the row space of `A` is equal to
`(OrbitSparsity.stackedMatrix A D).rank - A.rank`. -/
theorem finrank_projected_generators [Fintype m] [Fintype n] [Fintype k] [Field R]
    (A : Matrix m n R) (D : Matrix n k R) :
    Module.finrank R (LinearMap.range ((rowSpace A).mkQ.comp D.mulVecLin)) =
      (OrbitSparsity.stackedMatrix A D).rank - A.rank := by
  let U : Submodule R (n → R) := rowSpace A
  let V : Submodule R (n → R) := LinearMap.range (OrbitSparsity.stackedMatrix A D)ᵀ.mulVecLin
  have hV : V = U ⊔ LinearMap.range D.mulVecLin := range_stackedMatrix_transpose A D
  have hUV : U ≤ V := by
    rw [hV]
    exact le_sup_left
  let f : V →ₗ[R] (n → R) ⧸ U := U.mkQ.comp V.subtype
  have hrange : LinearMap.range f = LinearMap.range (U.mkQ.comp D.mulVecLin) := by
    calc
      LinearMap.range f = Submodule.map U.mkQ V := by
        rw [LinearMap.range_comp, Submodule.range_subtype]
      _ = Submodule.map U.mkQ U ⊔ Submodule.map U.mkQ (LinearMap.range D.mulVecLin) := by
        rw [hV, Submodule.map_sup]
      _ = ⊥ ⊔ LinearMap.range (U.mkQ.comp D.mulVecLin) := by
        congr 1
        · rw [eq_bot_iff]
          rintro _ ⟨x, hx, rfl⟩
          exact (Submodule.mem_bot R).mpr ((Submodule.Quotient.mk_eq_zero U).mpr hx)
        · rw [LinearMap.range_comp]
      _ = LinearMap.range (U.mkQ.comp D.mulVecLin) := bot_sup_eq _
  let eKer : LinearMap.ker f ≃ₗ[R] U :=
    { toFun := fun x => ⟨x.1.1, by
        have hx : U.mkQ x.1.1 = 0 := LinearMap.mem_ker.mp x.2
        exact (Submodule.Quotient.mk_eq_zero U).mp hx⟩
      invFun := fun u => ⟨⟨u.1, hUV u.2⟩, by
        change U.mkQ u.1 = 0
        exact (Submodule.Quotient.mk_eq_zero U).mpr u.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hker_rank : Module.finrank R (LinearMap.ker f) = A.rank := by
    rw [LinearEquiv.finrank_eq eKer]
    change Aᵀ.rank = A.rank
    exact Matrix.rank_transpose A
  have hV_rank : Module.finrank R V = (OrbitSparsity.stackedMatrix A D).rank := by
    change (OrbitSparsity.stackedMatrix A D)ᵀ.rank = (OrbitSparsity.stackedMatrix A D).rank
    exact Matrix.rank_transpose (OrbitSparsity.stackedMatrix A D)
  have hadd : Module.finrank R (LinearMap.range f) + Module.finrank R (LinearMap.ker f) =
      Module.finrank R V := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker_rank, hV_rank] at hadd
  exact Nat.eq_sub_of_add_eq hadd

/-- The projected generator rank is less than or equal to the ambient dimension. -/
theorem projected_rank_le_card [Fintype m] [Fintype n] [Fintype k] [Field R]
    (A : Matrix m n R) (D : Matrix n k R) :
    (OrbitSparsity.stackedMatrix A D).rank - A.rank ≤ Fintype.card n :=
  (Nat.sub_le _ _).trans (Matrix.rank_le_card_width (OrbitSparsity.stackedMatrix A D))

/-- The projected generator rank is less than or equal to the rank of `D`. -/
theorem projected_rank_le_rank [Fintype m] [Fintype n] [Fintype k] [Field R]
    (A : Matrix m n R) (D : Matrix n k R) :
    (OrbitSparsity.stackedMatrix A D).rank - A.rank ≤ D.rank :=
  Nat.sub_le_of_le_add (by
    rw [Nat.add_comm]
    exact OrbitSparsity.rank_stackedMatrix_le_add_rank A D)

/-- Extension from rational to real scalars preserves the rank after projection. -/
theorem projected_rank_castMatrix [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℚ) (D : Matrix n k ℚ) :
    (OrbitSparsity.stackedMatrix (RationalOrbit.castMatrix A) (RationalOrbit.castMatrix D)).rank -
        (RationalOrbit.castMatrix A).rank =
      (OrbitSparsity.stackedMatrix A D).rank - A.rank := by
  have hstack :
      RationalOrbit.castMatrix (OrbitSparsity.stackedMatrix A D) =
        OrbitSparsity.stackedMatrix (RationalOrbit.castMatrix A) (RationalOrbit.castMatrix D) := by
    ext r i
    rcases r with a | j <;> rfl
  rw [← hstack, OrbitSparsity.rank_castMatrix, OrbitSparsity.rank_castMatrix]

private lemma exists_primal_dep_dir
    [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (A : Matrix m n R) (D : Matrix n k R) (w : k → R)
    (hlt : (OrbitSparsity.stackedMatrix A D).rank - A.rank <
      (Finset.univ.filter fun j : k => w j ≠ 0).card) :
    ∃ (δy : m → R) (d : k → R),
      (∀ j : k, w j = 0 → d j = 0) ∧
      D *ᵥ d = Aᵀ *ᵥ δy ∧
      ∃ j ∈ Finset.univ.filter fun j : k => w j ≠ 0, 0 < d j := by
  classical
  let S : Finset k := Finset.univ.filter fun j : k => w j ≠ 0
  let U : Submodule R (n → R) := rowSpace A
  let extW : ({j : k // j ∈ S} → R) →ₗ[R] (k → R) :=
    { toFun := fun u j => if h : j ∈ S then u ⟨j, h⟩ else 0
      map_add' := fun u v => by
        funext j
        by_cases h : j ∈ S <;> simp [h]
      map_smul' := fun r u => by
        funext j
        by_cases h : j ∈ S <;> simp [h] }
  let ψ : ({j : k // j ∈ S} → R) →ₗ[R] LinearMap.range (U.mkQ.comp D.mulVecLin) :=
    (U.mkQ.comp D.mulVecLin).rangeRestrict.comp extW
  have hdom : Module.finrank R ({j : k // j ∈ S} → R) = S.card := by
    rw [Module.finrank_pi, Fintype.card_coe]
  have hcod : Module.finrank R (LinearMap.range (U.mkQ.comp D.mulVecLin)) =
      (OrbitSparsity.stackedMatrix A D).rank - A.rank :=
    finrank_projected_generators A D
  have hnot_inj : ¬ Function.Injective ψ := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [hdom, hcod] at hle
    exact not_lt_of_ge hle hlt
  have hker_ne : LinearMap.ker ψ ≠ ⊥ := by
    rwa [ne_eq, LinearMap.ker_eq_bot]
  obtain ⟨u, hu_ker, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let d₀ : k → R := extW u
  have hd₀_off : ∀ j : k, w j = 0 → d₀ j = 0 := by
    intro j hj
    have hnot : j ∉ S := by simp [S, hj]
    simp [d₀, extW, hnot]
  have hd₀_memU : D *ᵥ d₀ ∈ U := by
    have h0 : U.mkQ (D *ᵥ d₀) = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hu_ker)
    exact (Submodule.Quotient.mk_eq_zero U).mp h0
  obtain ⟨δy₀, hδy₀⟩ := hd₀_memU
  have hDd₀ : D *ᵥ d₀ = Aᵀ *ᵥ δy₀ := hδy₀.symm
  have hex_nz : ∃ j ∈ S, d₀ j ≠ 0 := by
    have hex_u : ∃ j : {j : k // j ∈ S}, u j ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hu_ne (funext hall)
    rcases hex_u with ⟨⟨j₀, hj₀⟩, hj₀_ne⟩
    refine ⟨j₀, hj₀, ?_⟩
    simpa [d₀, extW, hj₀] using hj₀_ne
  rcases hex_nz with ⟨j₀, hj₀S, hj₀_ne⟩
  rcases lt_or_gt_of_ne hj₀_ne with hlt0 | hgt0
  · refine ⟨-δy₀, -d₀, fun j hj => by simp [hd₀_off j hj], ?_, j₀, hj₀S, neg_pos.mpr hlt0⟩
    rw [Matrix.mulVec_neg, Matrix.mulVec_neg, hDd₀]
  · exact ⟨δy₀, d₀, hd₀_off, hDd₀, j₀, hj₀S, hgt0⟩

/-- A smaller support suffices modulo the row space of `A`.
The new support size is at most `(OrbitSparsity.stackedMatrix A D).rank - A.rank`. -/
theorem prune_primal_support
    [Fintype m] [Fintype n] [Fintype k]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (A : Matrix m n R) (c : n → R) (D : Matrix n k R)
    (y₀ : m → R) (w₀ : k → R)
    (hw₀ : ∀ j : k, 0 ≤ w₀ j)
    (heq₀ : c + Aᵀ *ᵥ y₀ = D *ᵥ w₀) :
    ∃ (y : m → R) (w : k → R),
      (∀ j : k, 0 ≤ w j) ∧
      c + Aᵀ *ᵥ y = D *ᵥ w ∧
      Function.support w ⊆ Function.support w₀ ∧
      Set.ncard (Function.support w) ≤ (OrbitSparsity.stackedMatrix A D).rank - A.rank := by
  classical
  suffices hmain :
      ∀ N : ℕ, ∀ (y : m → R) (w : k → R),
        (Finset.univ.filter fun j : k => w j ≠ 0).card ≤ N →
        (∀ j : k, 0 ≤ w j) →
        c + Aᵀ *ᵥ y = D *ᵥ w →
        ∃ (y' : m → R) (w' : k → R),
          (∀ j : k, 0 ≤ w' j) ∧
          c + Aᵀ *ᵥ y' = D *ᵥ w' ∧
          Function.support w' ⊆ Function.support w ∧
          Set.ncard (Function.support w') ≤ (OrbitSparsity.stackedMatrix A D).rank - A.rank by
    exact hmain (Finset.univ.filter fun j : k => w₀ j ≠ 0).card y₀ w₀ le_rfl hw₀ heq₀
  intro N
  induction N with
  | zero =>
    intro y w hcard hw heq
    have hncard0 : Set.ncard (Function.support w) = 0 := by
      have hset : Function.support w = ↑(Finset.univ.filter fun j : k => w j ≠ 0) := by
        ext j
        simp [Function.mem_support]
      rw [hset, Set.ncard_coe_Finset]
      omega
    exact ⟨y, w, hw, heq, subset_rfl, by omega⟩
  | succ N ih =>
    intro y w hcard hw heq
    let S : Finset k := Finset.univ.filter fun j : k => w j ≠ 0
    by_cases hbound : S.card ≤ (OrbitSparsity.stackedMatrix A D).rank - A.rank
    · have hncard : Set.ncard (Function.support w) = S.card := by
        have hset : Function.support w = (S : Set k) := by
          ext j
          simp [S, Function.mem_support]
        rw [hset, Set.ncard_coe_Finset]
      exact ⟨y, w, hw, heq, subset_rfl, hncard.symm ▸ hbound⟩
    · have hlt : (OrbitSparsity.stackedMatrix A D).rank - A.rank < S.card :=
        Nat.lt_of_not_ge hbound
      obtain ⟨δy, d, hd_off, hDd, j₀, hj₀S, hj₀_pos⟩ := exists_primal_dep_dir A D w hlt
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
      let y₁ : m → R := y - t • δy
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
      have heq₁ : c + Aᵀ *ᵥ y₁ = D *ᵥ w₁ := by
        simp only [y₁, w₁, Matrix.mulVec_sub, Matrix.mulVec_smul]
        rw [← hDd, ← heq]
        abel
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
      obtain ⟨y', w', hw'_nn, heq', hsupp', hncard'⟩ := ih y₁ w₁ hcard₁ hw₁_nn heq₁
      refine ⟨y', w', hw'_nn, heq', ?_, hncard'⟩
      intro j hj
      have hj₁ : j ∈ Function.support w₁ := hsupp' hj
      intro hw0
      exact hj₁ (by simp [w₁, hw0, hd_off j hw0])

end PrimalPruning

section Certificate

variable {m n k : Type*}

/-- A linear implication on real vectors for homogeneous rational constraints. -/
def RealImplies [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℚ) (c : n → ℚ) (D : Matrix n k ℚ) : Prop :=
  ∀ x : n → ℝ,
    RationalOrbit.castMatrix A *ᵥ x = 0 →
    (∀ j : k, 0 ≤ ((RationalOrbit.castMatrix D)ᵀ *ᵥ x) j) →
    0 ≤ RationalOrbit.castVec c ⬝ᵥ x

/-- Decidable Boolean test for an implication certificate `(y, w)`.
This test uses the zero-radius certificate test from `RationalCone`. -/
def checkImplication [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℚ) (c : n → ℚ) (D : Matrix n k ℚ)
    (y : m → ℚ) (w : k → ℚ) : Bool :=
  RationalCone.checkCertificate A c D y w 0 0

/-- Decidable Boolean test for a rational violation ray `x`. -/
def checkViolation [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℚ) (c : n → ℚ) (D : Matrix n k ℚ)
    (x : n → ℚ) : Bool :=
  decide (∀ a : m, (A *ᵥ x) a = 0) &&
  decide (∀ j : k, 0 ≤ (Dᵀ *ᵥ x) j) &&
  decide (c ⬝ᵥ x < 0)

/-- A rational certificate of an implication or a violation. -/
inductive Certificate (m n k : Type*) where
  | implies (y : m → ℚ) (w : k → ℚ) : Certificate m n k
  | violates (x : n → ℚ) : Certificate m n k

/-- A Boolean test for a supplied certificate. -/
def checkCertificate [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℚ) (c : n → ℚ) (D : Matrix n k ℚ) :
    Certificate m n k → Bool
  | .implies y w => checkImplication A c D y w
  | .violates x => checkViolation A c D x

/-- The implication test accepts `(y, w)` if and only if `w` is nonnegative and `c + Aᵀ *ᵥ y = D *ᵥ w`. -/
theorem checkImplication_eq_true_iff [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℚ) (c : n → ℚ) (D : Matrix n k ℚ)
    (y : m → ℚ) (w : k → ℚ) :
    checkImplication A c D y w = true ↔
      (∀ j : k, 0 ≤ w j) ∧ c + Aᵀ *ᵥ y = D *ᵥ w := by
  rw [checkImplication, RationalCone.checkCertificate_zero_iff]
  simp only [RationalCone.residualQ, RationalOrbit.reweightQ, sub_eq_zero]

/-- The violation test accepts `x` if and only if `A *ᵥ x = 0`, `Dᵀ *ᵥ x ≥ 0`, and `c ⬝ᵥ x < 0`. -/
theorem checkViolation_eq_true_iff [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℚ) (c : n → ℚ) (D : Matrix n k ℚ)
    (x : n → ℚ) :
    checkViolation A c D x = true ↔
      A *ᵥ x = 0 ∧ (∀ j : k, 0 ≤ (Dᵀ *ᵥ x) j) ∧ c ⬝ᵥ x < 0 := by
  simp only [checkViolation, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  constructor
  · rintro ⟨hker, hcone, hneg⟩
    exact ⟨funext hker, hcone, hneg⟩
  · rintro ⟨hker, hcone, hneg⟩
    exact ⟨fun a => congrFun hker a, hcone, hneg⟩

/-- An accepted implication certificate proves the implication for real vectors. -/
theorem checkImplication_sound [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℚ) (c : n → ℚ) (D : Matrix n k ℚ)
    (y : m → ℚ) (w : k → ℚ)
    (hcert : checkImplication A c D y w = true) :
    RealImplies A c D := by
  obtain ⟨_, _, _, _, hmax, _, _, _⟩ :=
    RationalCone.certificate_exact_minimax A c D y w 0 0 hcert
  intro x hx_ker hx_cone
  let s : ℝ := 1 + ∑ i : n, |x i|
  have hs_pos : 0 < s := by
    have hnn : 0 ≤ ∑ i : n, |x i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp only [s]
    linarith
  let z' : n → ℝ := -(s⁻¹ • x)
  have hz'_ker : RationalOrbit.castMatrix A *ᵥ z' = 0 := by
    simp [z', Matrix.mulVec_neg, Matrix.mulVec_smul, hx_ker]
  have hz'_cone : ∀ j : k, ((RationalOrbit.castMatrix D)ᵀ *ᵥ z') j ≤ 0 := by
    intro j
    simp only [z', Matrix.mulVec_neg, Matrix.mulVec_smul, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul, neg_nonpos]
    exact mul_nonneg (inv_nonneg.mpr hs_pos.le) (hx_cone j)
  have hz'_l1 : ∑ i : n, |z' i| ≤ 1 := by
    have hsum : ∑ i : n, |z' i| = s⁻¹ * ∑ i : n, |x i| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [z', abs_mul, abs_of_pos (inv_pos.mpr hs_pos)]
    rw [hsum, inv_mul_le_iff₀ hs_pos, mul_one]
    dsimp only [s]
    linarith
  have hle : RationalOrbit.castVec c ⬝ᵥ z' ≤ 0 := by
    simpa using hmax z' hz'_ker hz'_cone hz'_l1
  simp only [z', dotProduct_neg, dotProduct_smul, smul_eq_mul, neg_nonpos] at hle
  exact nonneg_of_mul_nonneg_right hle (inv_pos.mpr hs_pos)

private lemma castVec_mulVec {α β : Type*} [Fintype β]
    (M : Matrix α β ℚ) (v : β → ℚ) :
    RationalOrbit.castVec (M *ᵥ v) = RationalOrbit.castMatrix M *ᵥ RationalOrbit.castVec v := by
  funext a
  simp [RationalOrbit.castVec, RationalOrbit.castMatrix, Matrix.mulVec, dotProduct]

private lemma castMatrix_transpose {α β : Type*} (M : Matrix α β ℚ) :
    RationalOrbit.castMatrix Mᵀ = (RationalOrbit.castMatrix M)ᵀ := by
  ext a b
  rfl

private lemma cast_dotProduct {α : Type*} [Fintype α] (u v : α → ℚ) :
    ((u ⬝ᵥ v : ℚ) : ℝ) = RationalOrbit.castVec u ⬝ᵥ RationalOrbit.castVec v := by
  simp [RationalOrbit.castVec, dotProduct]

/-- An accepted violation certificate disproves the implication for real vectors. -/
theorem checkViolation_sound [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℚ) (c : n → ℚ) (D : Matrix n k ℚ)
    (x : n → ℚ)
    (hcert : checkViolation A c D x = true) :
    ¬ RealImplies A c D := by
  obtain ⟨hker, hcone, hneg⟩ := (checkViolation_eq_true_iff A c D x).mp hcert
  intro himp
  have hkerR : RationalOrbit.castMatrix A *ᵥ RationalOrbit.castVec x = 0 := by
    rw [← castVec_mulVec, hker]
    funext a
    simp [RationalOrbit.castVec]
  have hconeR : ∀ j : k, 0 ≤ ((RationalOrbit.castMatrix D)ᵀ *ᵥ RationalOrbit.castVec x) j := by
    intro j
    rw [← castMatrix_transpose, ← castVec_mulVec]
    unfold RationalOrbit.castVec
    exact_mod_cast hcone j
  have hgeR : 0 ≤ RationalOrbit.castVec c ⬝ᵥ RationalOrbit.castVec x :=
    himp (RationalOrbit.castVec x) hkerR hconeR
  have hltR : RationalOrbit.castVec c ⬝ᵥ RationalOrbit.castVec x < 0 := by
    rw [← cast_dotProduct]
    exact_mod_cast hneg
  linarith

/-- An accepted certificate proves or disproves the implication for real vectors. -/
theorem checkCertificate_sound [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℚ) (c : n → ℚ) (D : Matrix n k ℚ)
    (cert : Certificate m n k)
    (hcert : checkCertificate A c D cert = true) :
    match cert with
    | .implies _ _ => RealImplies A c D
    | .violates _ => ¬ RealImplies A c D := by
  cases cert with
  | implies y w => exact checkImplication_sound A c D y w hcert
  | violates x => exact checkViolation_sound A c D x hcert

end Certificate

section RationalFarkas

variable {m n k : Type*}

/-- Each valid implication has a rational certificate with support size at most `(OrbitSparsity.stackedMatrix A D).rank - A.rank`. -/
theorem exists_sparse_implication_certificate [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℚ) (c : n → ℚ) (D : Matrix n k ℚ)
    (himp : RealImplies A c D) :
    ∃ (y : m → ℚ) (w : k → ℚ),
      checkImplication A c D y w = true ∧
      (∀ j : k, 0 ≤ w j) ∧
      c + Aᵀ *ᵥ y = D *ᵥ w ∧
      Set.ncard (Function.support w) ≤ (OrbitSparsity.stackedMatrix A D).rank - A.rank ∧
      Set.ncard (Function.support w) ≤ D.rank ∧
      Set.ncard (Function.support w) ≤ Fintype.card n := by
  have hdual : ∀ z : n → ℚ, A *ᵥ z = 0 → (∀ j : k, (Dᵀ *ᵥ z) j ≤ 0) → c ⬝ᵥ z ≤ 0 := by
    intro z hz_ker hz_cone
    have hx_ker : RationalOrbit.castMatrix A *ᵥ RationalOrbit.castVec (-z) = 0 := by
      rw [← castVec_mulVec, Matrix.mulVec_neg, hz_ker, neg_zero]
      funext a
      simp [RationalOrbit.castVec]
    have hx_cone : ∀ j : k, 0 ≤ ((RationalOrbit.castMatrix D)ᵀ *ᵥ RationalOrbit.castVec (-z)) j := by
      intro j
      rw [← castMatrix_transpose, ← castVec_mulVec, Matrix.mulVec_neg]
      unfold RationalOrbit.castVec
      have hnn : 0 ≤ -((Dᵀ *ᵥ z) j) := neg_nonneg.mpr (hz_cone j)
      simpa using (show (0 : ℝ) ≤ ((-((Dᵀ *ᵥ z) j) : ℚ) : ℝ) by exact_mod_cast hnn)
    have hgeR : 0 ≤ RationalOrbit.castVec c ⬝ᵥ RationalOrbit.castVec (-z) :=
      himp (RationalOrbit.castVec (-z)) hx_ker hx_cone
    have hgeQ : (0 : ℚ) ≤ c ⬝ᵥ (-z) := by
      rw [← cast_dotProduct] at hgeR
      exact_mod_cast hgeR
    rw [dotProduct_neg, neg_nonneg] at hgeQ
    exact hgeQ
  obtain ⟨y₀, w₀, hw₀, hc₀⟩ := (RationalCone.rational_membership_iff_dual_nonpos A c D).mpr hdual
  have heq₀ : c + Aᵀ *ᵥ (-y₀) = D *ᵥ w₀ := by
    rw [hc₀, Matrix.mulVec_neg]
    abel
  obtain ⟨y, w, hw, heq, _, hcard⟩ := prune_primal_support A c D (-y₀) w₀ hw₀ heq₀
  have hcert : checkImplication A c D y w = true :=
    (checkImplication_eq_true_iff A c D y w).mpr ⟨hw, heq⟩
  exact ⟨y, w, hcert, hw, heq, hcard,
    hcard.trans (projected_rank_le_rank A D),
    hcard.trans (projected_rank_le_card A D)⟩

/-- Each invalid implication has a rational violation ray with sparse support. -/
theorem exists_sparse_violation_certificate [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℚ) (c : n → ℚ) (D : Matrix n k ℚ)
    (hfail : ¬ RealImplies A c D) :
    ∃ x : n → ℚ,
      checkViolation A c D x = true ∧
      A *ᵥ x = 0 ∧
      (∀ j : k, 0 ≤ (Dᵀ *ᵥ x) j) ∧
      (∑ i : n, |x i| ≤ 1) ∧
      c ⬝ᵥ x < 0 ∧
      Set.ncard (Function.support x) ≤
        (OrbitSparsity.activeStackedMatrix A D {j : k | (Dᵀ *ᵥ x) j = 0}).rank + 1 ∧
      Set.ncard (Function.support x) ≤ (OrbitSparsity.stackedMatrix A D).rank + 1 ∧
      Set.ncard (Function.support x) ≤ A.rank + D.rank + 1 ∧
      Set.ncard (Function.support x) ≤ A.rank + Fintype.card k + 1 ∧
      Set.ncard (Function.support x) ≤ Fintype.card m + Fintype.card k + 1 := by
  obtain ⟨y, w, z, r, hcert, hcard_act, hcard_stack, hcard_add, hcard_rk_k, hcard_m_k⟩ :=
    OrbitSparsity.exists_sparse_rational_certificate A c D
  obtain ⟨hr, hw, hres, hz_ker, hz_cone, hz_l1, hz_dot⟩ :=
    (RationalCone.checkCertificate_eq_true_iff A c D y w z r).mp hcert
  have hr_pos : 0 < r := by
    refine lt_of_le_of_ne hr ?_
    intro hr0
    have hr0' : r = 0 := hr0.symm
    subst hr0'
    have hres0 : RationalCone.residualQ A c D y w = 0 := by
      funext i
      exact abs_nonpos_iff.mp (hres i)
    have himp_cert : checkImplication A c D y w = true := by
      rw [checkImplication, RationalCone.checkCertificate_zero_iff]
      exact ⟨hw, hres0⟩
    exact hfail (checkImplication_sound A c D y w himp_cert)
  let x : n → ℚ := -z
  have hx_ker : A *ᵥ x = 0 := by
    simp [x, Matrix.mulVec_neg, hz_ker]
  have hx_cone : ∀ j : k, 0 ≤ (Dᵀ *ᵥ x) j := by
    intro j
    simp only [x, Matrix.mulVec_neg, Pi.neg_apply, neg_nonneg]
    exact hz_cone j
  have hx_l1 : ∑ i : n, |x i| ≤ 1 := by
    simpa [x] using hz_l1
  have hx_neg : c ⬝ᵥ x < 0 := by
    simp only [x, dotProduct_neg, hz_dot]
    linarith
  have hx_cert : checkViolation A c D x = true :=
    (checkViolation_eq_true_iff A c D x).mpr ⟨hx_ker, hx_cone, hx_neg⟩
  have hsupp_eq : Function.support x = Function.support z := by
    ext i
    simp [x, Function.mem_support]
  have hact_eq : {j : k | (Dᵀ *ᵥ x) j = 0} = {j : k | (Dᵀ *ᵥ z) j = 0} := by
    ext j
    simp [x, Matrix.mulVec_neg]
  rw [← hsupp_eq, ← hact_eq] at hcard_act
  rw [← hsupp_eq] at hcard_stack hcard_add hcard_rk_k hcard_m_k
  exact ⟨x, hx_cert, hx_ker, hx_cone, hx_l1, hx_neg,
    hcard_act, hcard_stack, hcard_add, hcard_rk_k, hcard_m_k⟩

/-- The implication holds for real vectors if and only if a sparse rational certificate exists. -/
theorem realImplies_iff_sparse_certificate [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℚ) (c : n → ℚ) (D : Matrix n k ℚ) :
    RealImplies A c D ↔
      ∃ (y : m → ℚ) (w : k → ℚ),
        checkImplication A c D y w = true ∧
        (∀ j : k, 0 ≤ w j) ∧
        c + Aᵀ *ᵥ y = D *ᵥ w ∧
        Set.ncard (Function.support w) ≤ (OrbitSparsity.stackedMatrix A D).rank - A.rank := by
  constructor
  · intro himp
    obtain ⟨y, w, hcert, hw, heq, hcard, _, _⟩ :=
      exists_sparse_implication_certificate A c D himp
    exact ⟨y, w, hcert, hw, heq, hcard⟩
  · rintro ⟨y, w, hcert, _, _, _⟩
    exact checkImplication_sound A c D y w hcert

/-- The rational Farkas alternative gives a sparse proof or a sparse counterexample. -/
theorem rational_farkas_dichotomy [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℚ) (c : n → ℚ) (D : Matrix n k ℚ) :
    (RealImplies A c D ∧
      ∃ (y : m → ℚ) (w : k → ℚ),
        checkCertificate A c D (.implies y w) = true ∧
        (∀ j : k, 0 ≤ w j) ∧
        c + Aᵀ *ᵥ y = D *ᵥ w ∧
        Set.ncard (Function.support w) ≤ (OrbitSparsity.stackedMatrix A D).rank - A.rank ∧
        Set.ncard (Function.support w) ≤ D.rank ∧
        Set.ncard (Function.support w) ≤ Fintype.card n) ∨
    (¬ RealImplies A c D ∧
      ∃ x : n → ℚ,
        checkCertificate A c D (.violates x) = true ∧
        A *ᵥ x = 0 ∧
        (∀ j : k, 0 ≤ (Dᵀ *ᵥ x) j) ∧
        (∑ i : n, |x i| ≤ 1) ∧
        c ⬝ᵥ x < 0 ∧
        Set.ncard (Function.support x) ≤
          (OrbitSparsity.activeStackedMatrix A D {j : k | (Dᵀ *ᵥ x) j = 0}).rank + 1 ∧
        Set.ncard (Function.support x) ≤ (OrbitSparsity.stackedMatrix A D).rank + 1 ∧
        Set.ncard (Function.support x) ≤ A.rank + D.rank + 1 ∧
        Set.ncard (Function.support x) ≤ A.rank + Fintype.card k + 1 ∧
        Set.ncard (Function.support x) ≤ Fintype.card m + Fintype.card k + 1) := by
  by_cases himp : RealImplies A c D
  · left
    exact ⟨himp, exists_sparse_implication_certificate A c D himp⟩
  · right
    exact ⟨himp, exists_sparse_violation_certificate A c D himp⟩

end RationalFarkas

section Examples

private def exA : Matrix (Fin 1) (Fin 3) ℚ := !![1, 1, 1]
private def exD : Matrix (Fin 3) (Fin 2) ℚ := !![1, 0; 0, 1; 0, 0]
private def exCImplies : Fin 3 → ℚ := ![2, 1, 1]
private def exCViolates : Fin 3 → ℚ := ![3, 0, 2]
private def exCertImplies : Certificate (Fin 1) (Fin 3) (Fin 2) := .implies ![-1] ![1, 0]
private def exCertViolates : Certificate (Fin 1) (Fin 3) (Fin 2) := .violates ![0, 1, -1]

#guard checkCertificate exA exCImplies exD exCertImplies = true
#guard checkCertificate exA exCImplies exD (.implies ![-1] ![-1, 0]) = false
#guard checkCertificate exA exCViolates exD exCertViolates = true
#guard checkCertificate exA exCViolates exD (.violates ![0, 0, 0]) = false

/-- The example implication passes the test. -/
theorem example_implies : RealImplies exA exCImplies exD := by
  refine checkCertificate_sound exA exCImplies exD exCertImplies ?_
  rw [exCertImplies, checkCertificate, checkImplication_eq_true_iff]
  refine ⟨?_, ?_⟩
  · intro j
    fin_cases j <;> norm_num
  · funext i
    fin_cases i <;>
      (simp [exA, exCImplies, exD, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two];
       try norm_num)

/-- The example violation passes the test. -/
theorem example_violates : ¬ RealImplies exA exCViolates exD := by
  refine checkCertificate_sound exA exCViolates exD exCertViolates ?_
  rw [exCertViolates, checkCertificate, checkViolation_eq_true_iff]
  refine ⟨?_, ?_, ?_⟩
  · funext a
    fin_cases a
    simp [exA, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · intro j
    fin_cases j <;> simp [exD, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [exCViolates, dotProduct, Fin.sum_univ_three]

end Examples

end RationalFarkas

#print axioms RationalFarkas.rank_le_stackedMatrix
#print axioms RationalFarkas.finrank_projected_generators
#print axioms RationalFarkas.projected_rank_le_card
#print axioms RationalFarkas.projected_rank_le_rank
#print axioms RationalFarkas.projected_rank_castMatrix
#print axioms RationalFarkas.prune_primal_support
#print axioms RationalFarkas.checkImplication_eq_true_iff
#print axioms RationalFarkas.checkViolation_eq_true_iff
#print axioms RationalFarkas.checkImplication_sound
#print axioms RationalFarkas.checkViolation_sound
#print axioms RationalFarkas.checkCertificate_sound
#print axioms RationalFarkas.exists_sparse_implication_certificate
#print axioms RationalFarkas.exists_sparse_violation_certificate
#print axioms RationalFarkas.realImplies_iff_sparse_certificate
#print axioms RationalFarkas.rational_farkas_dichotomy
#print axioms RationalFarkas.example_implies
#print axioms RationalFarkas.example_violates
