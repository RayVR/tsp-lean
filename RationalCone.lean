import OrbitCone
import RationalOrbit

open scoped BigOperators Matrix

namespace RationalCone

section Certificate

variable {m n k : Type*}

/-- Shift a rational cost vector by `Aᵀ *ᵥ y` and `-D *ᵥ w`. -/
def residualQ [Fintype m] [Fintype k]
    (A : Matrix m n ℚ) (c : n → ℚ) (D : Matrix n k ℚ)
    (y : m → ℚ) (w : k → ℚ) : n → ℚ :=
  RationalOrbit.reweightQ A c y - D *ᵥ w

/-- Decidable rational conditions for a cone minimax witness. -/
def checkCertificate [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℚ) (c : n → ℚ) (D : Matrix n k ℚ)
    (y : m → ℚ) (w : k → ℚ) (z : n → ℚ) (r : ℚ) : Bool :=
  decide (0 ≤ r) &&
  decide (∀ j : k, 0 ≤ w j) &&
  decide (∀ i : n, |residualQ A c D y w i| ≤ r) &&
  decide (∀ a : m, (A *ᵥ z) a = 0) &&
  decide (∀ j : k, (Dᵀ *ᵥ z) j ≤ 0) &&
  decide (∑ i : n, |z i| ≤ 1) &&
  decide (c ⬝ᵥ z = r)

/-- The Boolean checker accepts a witness if and only if all seven rational conditions are true. -/
theorem checkCertificate_eq_true_iff [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℚ) (c : n → ℚ) (D : Matrix n k ℚ)
    (y : m → ℚ) (w : k → ℚ) (z : n → ℚ) (r : ℚ) :
    checkCertificate A c D y w z r = true ↔
      0 ≤ r ∧
      (∀ j : k, 0 ≤ w j) ∧
      (∀ i : n, |residualQ A c D y w i| ≤ r) ∧
      A *ᵥ z = 0 ∧
      (∀ j : k, (Dᵀ *ᵥ z) j ≤ 0) ∧
      (∑ i : n, |z i| ≤ 1) ∧
      c ⬝ᵥ z = r := by
  simp only [checkCertificate, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  constructor
  · rintro ⟨hr, hw, hres, hker, hcone, hl1, hdot⟩
    exact ⟨hr, hw, hres, funext hker, hcone, hl1, hdot⟩
  · rintro ⟨hr, hw, hres, hker, hcone, hl1, hdot⟩
    exact ⟨hr, hw, hres, fun a => congrFun hker a, hcone, hl1, hdot⟩

private lemma castVec_mulVec {α β : Type*} [Fintype β]
    (M : Matrix α β ℚ) (v : β → ℚ) :
    RationalOrbit.castVec (M *ᵥ v) = RationalOrbit.castMatrix M *ᵥ RationalOrbit.castVec v := by
  funext a
  simp [RationalOrbit.castVec, RationalOrbit.castMatrix, Matrix.mulVec, dotProduct]

private lemma castMatrix_transpose {α β : Type*} (M : Matrix α β ℚ) :
    RationalOrbit.castMatrix Mᵀ = (RationalOrbit.castMatrix M)ᵀ := by
  ext a b
  rfl

private lemma castVec_residualQ [Fintype m] [Fintype k]
    (A : Matrix m n ℚ) (c : n → ℚ) (D : Matrix n k ℚ)
    (y : m → ℚ) (w : k → ℚ) :
    RationalOrbit.castVec (residualQ A c D y w) =
      EqualityOrbit.reweight (RationalOrbit.castMatrix A) (RationalOrbit.castVec c)
          (RationalOrbit.castVec y) -
        RationalOrbit.castMatrix D *ᵥ RationalOrbit.castVec w := by
  funext i
  simp [residualQ, RationalOrbit.reweightQ, RationalOrbit.castVec, RationalOrbit.castMatrix,
    EqualityOrbit.reweight, Matrix.mulVec, dotProduct]

private lemma cast_dotProduct {α : Type*} [Fintype α] (u v : α → ℚ) :
    ((u ⬝ᵥ v : ℚ) : ℝ) = RationalOrbit.castVec u ⬝ᵥ RationalOrbit.castVec v := by
  simp [RationalOrbit.castVec, dotProduct]

private lemma cast_sum_abs {α : Type*} [Fintype α] (v : α → ℚ) :
    ((∑ i : α, |v i| : ℚ) : ℝ) = ∑ i : α, |RationalOrbit.castVec v i| := by
  simp [RationalOrbit.castVec]

/-- An accepted rational witness shows that `r` is the exact optimum of the real cone problem.
The primal witness and the dual witness give `r`, and each positive weight gives a zero dual entry. -/
theorem certificate_exact_minimax [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℚ) (c : n → ℚ) (D : Matrix n k ℚ)
    (y : m → ℚ) (w : k → ℚ) (z : n → ℚ) (r : ℚ)
    (hcert : checkCertificate A c D y w z r = true) :
    (∀ j : k, 0 ≤ RationalOrbit.castVec w j) ∧
    ‖EqualityOrbit.reweight (RationalOrbit.castMatrix A) (RationalOrbit.castVec c)
        (RationalOrbit.castVec y) -
      RationalOrbit.castMatrix D *ᵥ RationalOrbit.castVec w‖ = (r : ℝ) ∧
    RationalOrbit.castVec c ⬝ᵥ RationalOrbit.castVec z = (r : ℝ) ∧
    (∀ (y' : m → ℝ) (w' : k → ℝ), (∀ j : k, 0 ≤ w' j) →
      (r : ℝ) ≤
        ‖EqualityOrbit.reweight (RationalOrbit.castMatrix A) (RationalOrbit.castVec c) y' -
          RationalOrbit.castMatrix D *ᵥ w'‖) ∧
    (∀ z' : n → ℝ,
      RationalOrbit.castMatrix A *ᵥ z' = 0 →
      (∀ j : k, ((RationalOrbit.castMatrix D)ᵀ *ᵥ z') j ≤ 0) →
      (∑ i : n, |z' i| ≤ 1) →
      RationalOrbit.castVec c ⬝ᵥ z' ≤ (r : ℝ)) ∧
    sInf { v : ℝ | ∃ (y' : m → ℝ) (w' : k → ℝ),
      (∀ j : k, 0 ≤ w' j) ∧
      v = ‖EqualityOrbit.reweight (RationalOrbit.castMatrix A) (RationalOrbit.castVec c) y' -
        RationalOrbit.castMatrix D *ᵥ w'‖ } = (r : ℝ) ∧
    sSup { v : ℝ | ∃ z' : n → ℝ,
      RationalOrbit.castMatrix A *ᵥ z' = 0 ∧
      (∀ j : k, ((RationalOrbit.castMatrix D)ᵀ *ᵥ z') j ≤ 0) ∧
      (∑ i : n, |z' i| ≤ 1) ∧
      v = RationalOrbit.castVec c ⬝ᵥ z' } = (r : ℝ) ∧
    (∀ j : k, 0 < w j → (Dᵀ *ᵥ z) j = 0) := by
  obtain ⟨hr, hw, hres, hker, hcone, hl1, hdot⟩ :=
    (checkCertificate_eq_true_iff A c D y w z r).mp hcert
  have hrR : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hwR : ∀ j : k, 0 ≤ RationalOrbit.castVec w j := fun j => by
    unfold RationalOrbit.castVec
    exact_mod_cast hw j
  have hkerR : RationalOrbit.castMatrix A *ᵥ RationalOrbit.castVec z = 0 := by
    rw [← castVec_mulVec, hker]
    funext a
    simp [RationalOrbit.castVec]
  have hconeR : ∀ j : k, ((RationalOrbit.castMatrix D)ᵀ *ᵥ RationalOrbit.castVec z) j ≤ 0 := by
    intro j
    rw [← castMatrix_transpose, ← castVec_mulVec]
    unfold RationalOrbit.castVec
    exact_mod_cast hcone j
  have hl1R : ∑ i : n, |RationalOrbit.castVec z i| ≤ 1 := by
    rw [← cast_sum_abs]
    exact_mod_cast hl1
  have hdotR : RationalOrbit.castVec c ⬝ᵥ RationalOrbit.castVec z = (r : ℝ) := by
    rw [← cast_dotProduct, hdot]
  have hnorm_le :
      ‖EqualityOrbit.reweight (RationalOrbit.castMatrix A) (RationalOrbit.castVec c)
          (RationalOrbit.castVec y) -
        RationalOrbit.castMatrix D *ᵥ RationalOrbit.castVec w‖ ≤ (r : ℝ) := by
    rw [pi_norm_le_iff_of_nonneg hrR]
    intro i
    rw [← castVec_residualQ, Real.norm_eq_abs]
    have hi : (|residualQ A c D y w i| : ℝ) ≤ (r : ℝ) := by exact_mod_cast hres i
    simpa [RationalOrbit.castVec] using hi
  have hnorm_ge :
      (r : ℝ) ≤
        ‖EqualityOrbit.reweight (RationalOrbit.castMatrix A) (RationalOrbit.castVec c)
            (RationalOrbit.castVec y) -
          RationalOrbit.castMatrix D *ᵥ RationalOrbit.castVec w‖ := by
    rw [← hdotR]
    exact OrbitCone.weak_duality (RationalOrbit.castMatrix A) (RationalOrbit.castVec c)
      (RationalOrbit.castMatrix D) (RationalOrbit.castVec y) (RationalOrbit.castVec w)
      (RationalOrbit.castVec z) hwR hkerR hconeR hl1R
  have hnorm_eq :
      ‖EqualityOrbit.reweight (RationalOrbit.castMatrix A) (RationalOrbit.castVec c)
          (RationalOrbit.castVec y) -
        RationalOrbit.castMatrix D *ᵥ RationalOrbit.castVec w‖ = (r : ℝ) :=
    le_antisymm hnorm_le hnorm_ge
  have hmin : ∀ (y' : m → ℝ) (w' : k → ℝ), (∀ j : k, 0 ≤ w' j) →
      (r : ℝ) ≤
        ‖EqualityOrbit.reweight (RationalOrbit.castMatrix A) (RationalOrbit.castVec c) y' -
          RationalOrbit.castMatrix D *ᵥ w'‖ := by
    intro y' w' hw'
    rw [← hdotR]
    exact OrbitCone.weak_duality (RationalOrbit.castMatrix A) (RationalOrbit.castVec c)
      (RationalOrbit.castMatrix D) y' w' (RationalOrbit.castVec z) hw' hkerR hconeR hl1R
  have hmax : ∀ z' : n → ℝ,
      RationalOrbit.castMatrix A *ᵥ z' = 0 →
      (∀ j : k, ((RationalOrbit.castMatrix D)ᵀ *ᵥ z') j ≤ 0) →
      (∑ i : n, |z' i| ≤ 1) →
      RationalOrbit.castVec c ⬝ᵥ z' ≤ (r : ℝ) := by
    intro z' hz'_ker hz'_cone hz'_l1
    rw [← hnorm_eq]
    exact OrbitCone.weak_duality (RationalOrbit.castMatrix A) (RationalOrbit.castVec c)
      (RationalOrbit.castMatrix D) (RationalOrbit.castVec y) (RationalOrbit.castVec w)
      z' hwR hz'_ker hz'_cone hz'_l1
  have hinf :
      sInf { v : ℝ | ∃ (y' : m → ℝ) (w' : k → ℝ),
        (∀ j : k, 0 ≤ w' j) ∧
        v = ‖EqualityOrbit.reweight (RationalOrbit.castMatrix A) (RationalOrbit.castVec c) y' -
          RationalOrbit.castMatrix D *ᵥ w'‖ } = (r : ℝ) := by
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨0, ?_⟩ ⟨RationalOrbit.castVec y, RationalOrbit.castVec w, hwR, hnorm_eq.symm⟩
      rintro v ⟨y', w', _, rfl⟩
      exact norm_nonneg _
    · refine le_csInf
        ⟨(r : ℝ), RationalOrbit.castVec y, RationalOrbit.castVec w, hwR, hnorm_eq.symm⟩ ?_
      rintro v ⟨y', w', hw', rfl⟩
      exact hmin y' w' hw'
  have hsup :
      sSup { v : ℝ | ∃ z' : n → ℝ,
        RationalOrbit.castMatrix A *ᵥ z' = 0 ∧
        (∀ j : k, ((RationalOrbit.castMatrix D)ᵀ *ᵥ z') j ≤ 0) ∧
        (∑ i : n, |z' i| ≤ 1) ∧
        v = RationalOrbit.castVec c ⬝ᵥ z' } = (r : ℝ) := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨(r : ℝ), RationalOrbit.castVec z, hkerR, hconeR, hl1R, hdotR.symm⟩ ?_
      rintro v ⟨z', hz'_ker, hz'_cone, hz'_l1, rfl⟩
      exact hmax z' hz'_ker hz'_cone hz'_l1
    · refine le_csSup ?_ ⟨RationalOrbit.castVec z, hkerR, hconeR, hl1R, hdotR.symm⟩
      refine ⟨(r : ℝ), ?_⟩
      rintro v ⟨z', hz'_ker, hz'_cone, hz'_l1, rfl⟩
      exact hmax z' hz'_ker hz'_cone hz'_l1
  have hcomp : ∀ j : k, 0 < w j → (Dᵀ *ᵥ z) j = 0 := by
    intro j hwj
    have hwjR : 0 < RationalOrbit.castVec w j := by
      unfold RationalOrbit.castVec
      exact_mod_cast hwj
    have h0R : ((RationalOrbit.castMatrix D)ᵀ *ᵥ RationalOrbit.castVec z) j = 0 :=
      OrbitCone.complementary_slackness (RationalOrbit.castMatrix A) (RationalOrbit.castVec c)
        (RationalOrbit.castMatrix D) (RationalOrbit.castVec y) (RationalOrbit.castVec w)
        (RationalOrbit.castVec z) hwR hkerR hconeR hl1R (hnorm_eq.trans hdotR.symm) j hwjR
    apply Rat.cast_injective (α := ℝ)
    rw [← castMatrix_transpose, ← castVec_mulVec] at h0R
    simpa [RationalOrbit.castVec] using h0R
  exact ⟨hwR, hnorm_eq, hdotR, hmin, hmax, hinf, hsup, hcomp⟩

end Certificate

section LinearSystem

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

private lemma ratLinearMap_ratCast (φ : ℝ →ₗ[ℚ] ℚ) (hφ1 : φ 1 = 1) (q : ℚ) :
    φ (q : ℝ) = q := by
  have h := φ.map_smul q (1 : ℝ)
  rw [Rat.smul_def, mul_one, hφ1, smul_eq_mul, mul_one] at h
  exact h

private lemma ratLinearMap_mulVec {α β : Type*} [Fintype β]
    (φ : ℝ →ₗ[ℚ] ℚ) (M : Matrix α β ℚ) (x : β → ℝ) (a : α) :
    (M *ᵥ (fun b => φ (x b))) a = φ ((RationalOrbit.castMatrix M *ᵥ x) a) := by
  simp only [Matrix.mulVec, dotProduct, RationalOrbit.castMatrix, Matrix.map_apply, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h := φ.map_smul (M a b) (x b)
  rw [Rat.smul_def, smul_eq_mul] at h
  exact h.symm

private lemma mulVec_sum {α β R : Type*} [Fintype α] [Fintype β] [CommSemiring R]
    (M : Matrix α β R) {ι : Type*} (s : Finset ι) (f : ι → β → R) :
    M *ᵥ ∑ t ∈ s, f t = ∑ t ∈ s, M *ᵥ f t := by
  change Matrix.mulVecLin M (∑ t ∈ s, f t) = ∑ t ∈ s, Matrix.mulVecLin M (f t)
  exact map_sum (Matrix.mulVecLin M) f s

private lemma ker_ratCast_decomp {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (B : Matrix α β ℚ) (d : β → ℝ) (hd : RationalOrbit.castMatrix B *ᵥ d = 0) :
    ∃ u : β → (β → ℚ),
      (∀ t : β, B *ᵥ u t = 0) ∧
      d = ∑ t : β, d t • RationalOrbit.castVec (u t) := by
  let K : Submodule ℚ (β → ℚ) := LinearMap.ker (Matrix.mulVecLin B)
  obtain ⟨C, hKC⟩ := Submodule.exists_isCompl K
  have hdecomp : ∀ t : β, ∃ u_t : β → ℚ, ∃ v_t : C,
      B *ᵥ u_t = 0 ∧ u_t + (v_t : β → ℚ) = Pi.single t (1 : ℚ) := by
    intro t
    have hmem : (Pi.single t (1 : ℚ) : β → ℚ) ∈ K ⊔ C := by
      rw [hKC.sup_eq_top]
      trivial
    rcases Submodule.mem_sup.mp hmem with ⟨u_t, hu_t, v_t, hv_t, huv_t⟩
    exact ⟨u_t, ⟨v_t, hv_t⟩, LinearMap.mem_ker.mp hu_t, huv_t⟩
  choose u v hu_ker huv using hdecomp
  have hd_split :
      d = (∑ t : β, d t • RationalOrbit.castVec (u t)) +
        ∑ t : β, d t • RationalOrbit.castVec (v t : β → ℚ) := by
    rw [← Finset.sum_add_distrib]
    funext b
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have hterm :
        ∀ t : β,
          d t * RationalOrbit.castVec (u t) b +
            d t * RationalOrbit.castVec (v t : β → ℚ) b =
            d t * (((Pi.single t (1 : ℚ) : β → ℚ) b : ℚ) : ℝ) := by
      intro t
      rw [← mul_add]
      congr 1
      have h := congrFun (huv t) b
      simpa [RationalOrbit.castVec] using congrArg ((↑) : ℚ → ℝ) h
    simp_rw [hterm]
    simp [Pi.single_apply, apply_ite]
  let bC := Module.finBasis ℚ C
  let coeff : Fin (Module.finrank ℚ C) → ℝ :=
    fun s => ∑ t : β, d t * ((bC.repr (v t) s : ℚ) : ℝ)
  have hw_eq :
      ∑ t : β, d t • RationalOrbit.castVec (v t : β → ℚ) =
        ∑ s : Fin (Module.finrank ℚ C), coeff s • RationalOrbit.castVec (bC s : β → ℚ) := by
    have hv_repr :
        ∀ t : β,
          RationalOrbit.castVec (v t : β → ℚ) =
            ∑ s : Fin (Module.finrank ℚ C),
              ((bC.repr (v t) s : ℚ) : ℝ) • RationalOrbit.castVec (bC s : β → ℚ) := by
      intro t
      have hrepr :
          (v t : β → ℚ) =
            ∑ s : Fin (Module.finrank ℚ C), bC.repr (v t) s • (bC s : β → ℚ) := by
        simpa using congrArg Subtype.val (bC.sum_repr (v t)).symm
      funext b
      rw [RationalOrbit.castVec, hrepr]
      simp [RationalOrbit.castVec]
    simp_rw [hv_repr, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_smul]
  have hw_ker :
      RationalOrbit.castMatrix B *ᵥ
        (∑ s : Fin (Module.finrank ℚ C), coeff s • RationalOrbit.castVec (bC s : β → ℚ)) = 0 := by
    have hu_kerR :
        RationalOrbit.castMatrix B *ᵥ (∑ t : β, d t • RationalOrbit.castVec (u t)) = 0 := by
      rw [mulVec_sum]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [Matrix.mulVec_smul, ← castVec_mulVec, hu_ker t]
      ext a
      simp [RationalOrbit.castVec]
    rw [← hw_eq]
    have h0 :
        RationalOrbit.castMatrix B *ᵥ
          ((∑ t : β, d t • RationalOrbit.castVec (u t)) +
            ∑ t : β, d t • RationalOrbit.castVec (v t : β → ℚ)) = 0 := by
      rw [← hd_split]
      exact hd
    rw [Matrix.mulVec_add, hu_kerR, zero_add] at h0
    exact h0
  have hcoeff_zero : ∀ s : Fin (Module.finrank ℚ C), coeff s = 0 := by
    intro s₀
    refine Classical.byContradiction fun hne => ?_
    obtain ⟨φ, hφ⟩ := exists_ratLinearMap_apply_eq_one hne
    let wQ : C := ∑ s : Fin (Module.finrank ℚ C), φ (coeff s) • bC s
    have hwQ_ker : B *ᵥ (wQ : β → ℚ) = 0 := by
      funext a
      have hcoord :
          (∑ s : Fin (Module.finrank ℚ C), coeff s • RationalOrbit.castVec (bC s : β → ℚ)) =
            fun b => ∑ s : Fin (Module.finrank ℚ C), coeff s * ((bC s : β → ℚ) b : ℝ) := by
        funext b
        simp [RationalOrbit.castVec]
      have hwQ_val :
          (wQ : β → ℚ) = fun b =>
            φ ((∑ s : Fin (Module.finrank ℚ C),
              coeff s • RationalOrbit.castVec (bC s : β → ℚ)) b) := by
        funext b
        rw [hcoord]
        simp only [wQ, AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        have h := φ.map_smul ((bC s : β → ℚ) b) (coeff s)
        rw [Rat.smul_def, smul_eq_mul] at h
        rw [mul_comm, ← h, mul_comm]
      rw [hwQ_val, ratLinearMap_mulVec, hw_ker]
      simp
    have hwQ_memK : (wQ : β → ℚ) ∈ K := LinearMap.mem_ker.mpr hwQ_ker
    have hwQ_bot : (wQ : β → ℚ) ∈ K ⊓ C := ⟨hwQ_memK, wQ.property⟩
    rw [hKC.inf_eq_bot, Submodule.mem_bot] at hwQ_bot
    have hwQ_eq0 : wQ = 0 := Subtype.ext hwQ_bot
    have hcoeff0 : φ (coeff s₀) = 0 := by
      have hrepr := bC.repr.map_eq_zero_iff.mpr hwQ_eq0
      have hlin : bC.repr wQ s₀ = φ (coeff s₀) := by
        simp [wQ, Finsupp.single_apply]
      rw [← hlin, hrepr, Finsupp.zero_apply]
    exact one_ne_zero (hφ.symm.trans hcoeff0)
  have hw_zero : ∑ t : β, d t • RationalOrbit.castVec (v t : β → ℚ) = 0 := by
    rw [hw_eq]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [hcoeff_zero s, zero_smul]
  refine ⟨u, hu_ker, ?_⟩
  conv_lhs => rw [hd_split]
  rw [hw_zero, add_zero]

/-- If a finite system of linear inequalities with rational entries has a real solution, then it has a rational solution. -/
theorem exists_rat_mulVec_le {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℚ) (b : α → ℚ)
    (hx : ∃ x : β → ℝ, ∀ r : α, (RationalOrbit.castMatrix M *ᵥ x) r ≤ (b r : ℝ)) :
    ∃ xQ : β → ℚ, ∀ r : α, (M *ᵥ xQ) r ≤ b r := by
  classical
  obtain ⟨x, hx_le⟩ := hx
  let MR : Matrix α β ℝ := RationalOrbit.castMatrix M
  obtain ⟨φ₁, hφ₁⟩ := exists_ratLinearMap_apply_eq_one (one_ne_zero : (1 : ℝ) ≠ 0)
  let S : Finset α := Finset.univ.filter fun r => (MR *ᵥ x) r = (b r : ℝ)
  let pQ : β → ℚ := fun t => φ₁ (x t)
  have hpQ_S : ∀ r ∈ S, (M *ᵥ pQ) r = b r := by
    intro r hr
    have hrR : (MR *ᵥ x) r = (b r : ℝ) := (Finset.mem_filter.mp hr).2
    have h1 := ratLinearMap_mulVec φ₁ M x r
    change (M *ᵥ pQ) r = φ₁ ((MR *ᵥ x) r) at h1
    rw [hrR, ratLinearMap_ratCast φ₁ hφ₁ (b r)] at h1
    exact h1
  let B : Matrix {r : α // r ∈ S} β ℚ := Matrix.submatrix M Subtype.val id
  let dR : β → ℝ := x - RationalOrbit.castVec pQ
  have hdR_ker : RationalOrbit.castMatrix B *ᵥ dR = 0 := by
    funext ⟨r, hr⟩
    have hB : (RationalOrbit.castMatrix B *ᵥ dR) ⟨r, hr⟩ = (MR *ᵥ dR) r := rfl
    rw [hB]
    have hdiff : (MR *ᵥ dR) r = (MR *ᵥ x) r - (MR *ᵥ RationalOrbit.castVec pQ) r := by
      simp [dR, Matrix.mulVec_sub]
    rw [hdiff, ← castVec_mulVec]
    have h1 : (MR *ᵥ x) r = (b r : ℝ) := (Finset.mem_filter.mp hr).2
    have h2 : (M *ᵥ pQ) r = b r := hpQ_S r hr
    simp [h1, h2, RationalOrbit.castVec]
  obtain ⟨u, hu_ker, hdR_decomp⟩ := ker_ratCast_decomp B dR hdR_ker
  have hu_S : ∀ t : β, ∀ r ∈ S, (M *ᵥ u t) r = 0 := fun t r hr =>
    congrFun (hu_ker t) ⟨r, hr⟩
  let gap : α → ℝ := fun r => if r ∈ S then 1 else (b r : ℝ) - (MR *ᵥ x) r
  have hgap_pos : ∀ r : α, 0 < gap r := by
    intro r
    dsimp only [gap]
    split_ifs with hr
    · norm_num
    · have hle : (MR *ᵥ x) r ≤ (b r : ℝ) := hx_le r
      have hne : (MR *ᵥ x) r ≠ (b r : ℝ) := by
        simpa [S] using hr
      linarith [lt_of_le_of_ne hle hne]
  let δ : ℝ := (insert (1 : ℝ) (Finset.univ.image gap)).min' (Finset.insert_nonempty _ _)
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_min'_iff]
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · norm_num
    · rcases Finset.mem_image.mp hv' with ⟨r, _, rfl⟩
      exact hgap_pos r
  have hδ_le : ∀ r : α, δ ≤ gap r := fun r =>
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem gap (Finset.mem_univ r)))
  let N : ℝ := 1 + ∑ r : α, ∑ t : β, |(MR *ᵥ RationalOrbit.castVec (u t)) r|
  have hN_pos : 0 < N := by
    dsimp only [N]
    have hnn : 0 ≤ ∑ r : α, ∑ t : β, |(MR *ᵥ RationalOrbit.castVec (u t)) r| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have happrox : ∀ t : β, ∃ q : ℚ, |(q : ℝ) - dR t| < δ / N := by
    intro t
    have hlt : dR t - δ / N < dR t + δ / N := by
      have hpos' : 0 < δ / N := div_pos hδ_pos hN_pos
      linarith
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq using happrox
  let xQ : β → ℚ := pQ + ∑ t : β, q t • u t
  refine ⟨xQ, fun r => ?_⟩
  by_cases hrS : r ∈ S
  · have hrow : (M *ᵥ xQ) r = (M *ᵥ pQ) r + ∑ t : β, q t * (M *ᵥ u t) r := by
      simp [xQ, Matrix.mulVec_add, mulVec_sum, Matrix.mulVec_smul]
    have hsum0 : ∑ t : β, q t * (M *ᵥ u t) r = 0 :=
      Finset.sum_eq_zero fun t _ => by rw [hu_S t r hrS, mul_zero]
    rw [hrow, hsum0, add_zero, hpQ_S r hrS]
  · have hxQ_sub : RationalOrbit.castVec xQ - x =
        ∑ t : β, ((q t : ℝ) - dR t) • RationalOrbit.castVec (u t) := by
      have hx_eq : x = RationalOrbit.castVec pQ +
          ∑ t : β, dR t • RationalOrbit.castVec (u t) := by
        rw [← hdR_decomp]
        simp [dR]
      have hxQ_cast :
          RationalOrbit.castVec xQ =
            RationalOrbit.castVec pQ + ∑ t : β, (q t : ℝ) • RationalOrbit.castVec (u t) := by
        funext b'
        simp [xQ, RationalOrbit.castVec]
      rw [hxQ_cast, hx_eq, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [sub_smul]
    have hdiff_eq :
        (MR *ᵥ RationalOrbit.castVec xQ) r - (MR *ᵥ x) r =
          ∑ t : β, ((q t : ℝ) - dR t) * (MR *ᵥ RationalOrbit.castVec (u t)) r := by
      have h1 : MR *ᵥ RationalOrbit.castVec xQ - MR *ᵥ x = MR *ᵥ (RationalOrbit.castVec xQ - x) := by
        rw [Matrix.mulVec_sub]
      have h2 := congrFun h1 r
      rw [hxQ_sub, mulVec_sum] at h2
      simpa [Matrix.mulVec_smul] using h2
    have hdiff_lt : |(MR *ᵥ RationalOrbit.castVec xQ) r - (MR *ᵥ x) r| < δ := by
      rw [hdiff_eq]
      have hbound1 :
          |∑ t : β, ((q t : ℝ) - dR t) * (MR *ᵥ RationalOrbit.castVec (u t)) r| ≤
            ∑ t : β, |(q t : ℝ) - dR t| * |(MR *ᵥ RationalOrbit.castVec (u t)) r| := by
        calc
          |∑ t : β, ((q t : ℝ) - dR t) * (MR *ᵥ RationalOrbit.castVec (u t)) r|
              ≤ ∑ t : β, |((q t : ℝ) - dR t) * (MR *ᵥ RationalOrbit.castVec (u t)) r| :=
                  Finset.abs_sum_le_sum_abs _ _
          _ = ∑ t : β, |(q t : ℝ) - dR t| * |(MR *ᵥ RationalOrbit.castVec (u t)) r| := by
                  refine Finset.sum_congr rfl fun t _ => abs_mul _ _
      have hbound2 :
          ∑ t : β, |(q t : ℝ) - dR t| * |(MR *ᵥ RationalOrbit.castVec (u t)) r| ≤
            (δ / N) * ∑ t : β, |(MR *ᵥ RationalOrbit.castVec (u t)) r| := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun t _ => ?_
        exact mul_le_mul_of_nonneg_right (le_of_lt (hq t)) (abs_nonneg _)
      have hsum_lt_N : ∑ t : β, |(MR *ᵥ RationalOrbit.castVec (u t)) r| < N := by
        dsimp only [N]
        have hle_all :
            ∑ t : β, |(MR *ᵥ RationalOrbit.castVec (u t)) r| ≤
              ∑ r' : α, ∑ t : β, |(MR *ᵥ RationalOrbit.castVec (u t)) r'| :=
          Finset.single_le_sum
            (f := fun r' => ∑ t : β, |(MR *ᵥ RationalOrbit.castVec (u t)) r'|)
            (fun r' _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ r)
        linarith [hle_all]
      have hbound3 : (δ / N) * ∑ t : β, |(MR *ᵥ RationalOrbit.castVec (u t)) r| < δ := by
        have h1 : (δ / N) * ∑ t : β, |(MR *ᵥ RationalOrbit.castVec (u t)) r| < (δ / N) * N :=
          mul_lt_mul_of_pos_left hsum_lt_N (div_pos hδ_pos hN_pos)
        rwa [div_mul_cancel₀ _ hN_pos.ne'] at h1
      exact lt_of_le_of_lt (hbound1.trans hbound2) hbound3
    have hgap_r : δ ≤ (b r : ℝ) - (MR *ᵥ x) r := by
      have h := hδ_le r
      simpa [gap, if_neg hrS] using h
    have hleR : (MR *ᵥ RationalOrbit.castVec xQ) r ≤ (b r : ℝ) := by
      have hdiff := abs_lt.mp hdiff_lt
      linarith
    have hleQ : (((M *ᵥ xQ) r : ℚ) : ℝ) ≤ (b r : ℝ) := by
      have hcast : (((M *ᵥ xQ) r : ℚ) : ℝ) = (MR *ᵥ RationalOrbit.castVec xQ) r :=
        congrFun (castVec_mulVec M xQ) r
      rw [hcast]
      exact hleR
    exact_mod_cast hleQ

/-- If a finite system of linear equalities and inequalities with rational entries has a real solution, then it has a rational solution. -/
theorem exists_rat_mulVec_eq_and_le {α γ β : Type*} [Fintype α] [Fintype γ] [Fintype β]
    (E : Matrix α β ℚ) (bE : α → ℚ)
    (G : Matrix γ β ℚ) (bG : γ → ℚ)
    (hx : ∃ x : β → ℝ,
      RationalOrbit.castMatrix E *ᵥ x = RationalOrbit.castVec bE ∧
      ∀ r : γ, (RationalOrbit.castMatrix G *ᵥ x) r ≤ (bG r : ℝ)) :
    ∃ xQ : β → ℚ, E *ᵥ xQ = bE ∧ ∀ r : γ, (G *ᵥ xQ) r ≤ bG r := by
  let M : Matrix ((α ⊕ α) ⊕ γ) β ℚ
    | Sum.inl (Sum.inl a), t => E a t
    | Sum.inl (Sum.inr a), t => -E a t
    | Sum.inr r, t => G r t
  let b : (α ⊕ α) ⊕ γ → ℚ
    | Sum.inl (Sum.inl a) => bE a
    | Sum.inl (Sum.inr a) => -bE a
    | Sum.inr r => bG r
  have hreal : ∃ x : β → ℝ, ∀ row : (α ⊕ α) ⊕ γ, (RationalOrbit.castMatrix M *ᵥ x) row ≤ (b row : ℝ) := by
    obtain ⟨x, hxE, hxG⟩ := hx
    refine ⟨x, fun row => ?_⟩
    rcases row with (a | a) | r
    · have ha := congrFun hxE a
      change (RationalOrbit.castMatrix E *ᵥ x) a ≤ (bE a : ℝ)
      rw [ha]
      rfl
    · have ha := congrFun hxE a
      have hneg : (RationalOrbit.castMatrix M *ᵥ x) (Sum.inl (Sum.inr a)) =
          -((RationalOrbit.castMatrix E *ᵥ x) a) := by
        simp [M, RationalOrbit.castMatrix, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
      rw [hneg, ha]
      simp [b, RationalOrbit.castVec]
    · exact hxG r
  obtain ⟨xQ, hxQ⟩ := exists_rat_mulVec_le M b hreal
  refine ⟨xQ, ?_, ?_⟩
  · funext a
    have h1 : (E *ᵥ xQ) a ≤ bE a := hxQ (Sum.inl (Sum.inl a))
    have h2 : -((E *ᵥ xQ) a) ≤ -bE a := by
      have hraw := hxQ (Sum.inl (Sum.inr a))
      have hneg : (M *ᵥ xQ) (Sum.inl (Sum.inr a)) = -((E *ᵥ xQ) a) := by
        simp [M, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
      simpa [b, hneg] using hraw
    linarith
  · intro r
    exact hxQ (Sum.inr r)

end LinearSystem

section RationalExistence

variable {m n k : Type*}

private abbrev SysVar (m n k : Type*) := ((m ⊕ k) ⊕ (n ⊕ n)) ⊕ Unit
private abbrev SysEqRow (m : Type*) := m ⊕ Unit
private abbrev SysIneqRow (n k : Type*) := ((k ⊕ Unit) ⊕ (n ⊕ n)) ⊕ ((Unit ⊕ k) ⊕ (n ⊕ n))

private def sysE (A : Matrix m n ℚ) (c : n → ℚ) : Matrix (SysEqRow m) (SysVar m n k) ℚ
  | Sum.inl a, Sum.inl (Sum.inr (Sum.inl i)) => A a i
  | Sum.inl a, Sum.inl (Sum.inr (Sum.inr i)) => -A a i
  | Sum.inl _, _ => 0
  | Sum.inr (), Sum.inl (Sum.inr (Sum.inl i)) => c i
  | Sum.inr (), Sum.inl (Sum.inr (Sum.inr i)) => -c i
  | Sum.inr (), Sum.inr () => -1
  | Sum.inr (), _ => 0

private def sysBE : SysEqRow m → ℚ
  | _ => 0

private def sysG [DecidableEq n] [DecidableEq k]
    (A : Matrix m n ℚ) (D : Matrix n k ℚ) : Matrix (SysIneqRow n k) (SysVar m n k) ℚ
  | Sum.inl (Sum.inl (Sum.inl j)), Sum.inl (Sum.inl (Sum.inr j')) => if j' = j then -1 else 0
  | Sum.inl (Sum.inl (Sum.inl _)), _ => 0
  | Sum.inl (Sum.inl (Sum.inr ())), Sum.inr () => -1
  | Sum.inl (Sum.inl (Sum.inr ())), _ => 0
  | Sum.inl (Sum.inr (Sum.inl i)), Sum.inl (Sum.inr (Sum.inl i')) => if i' = i then -1 else 0
  | Sum.inl (Sum.inr (Sum.inl _)), _ => 0
  | Sum.inl (Sum.inr (Sum.inr i)), Sum.inl (Sum.inr (Sum.inr i')) => if i' = i then -1 else 0
  | Sum.inl (Sum.inr (Sum.inr _)), _ => 0
  | Sum.inr (Sum.inl (Sum.inl ())), Sum.inl (Sum.inr (Sum.inl _)) => 1
  | Sum.inr (Sum.inl (Sum.inl ())), Sum.inl (Sum.inr (Sum.inr _)) => 1
  | Sum.inr (Sum.inl (Sum.inl ())), _ => 0
  | Sum.inr (Sum.inl (Sum.inr j)), Sum.inl (Sum.inr (Sum.inl i)) => D i j
  | Sum.inr (Sum.inl (Sum.inr j)), Sum.inl (Sum.inr (Sum.inr i)) => -D i j
  | Sum.inr (Sum.inl (Sum.inr _)), _ => 0
  | Sum.inr (Sum.inr (Sum.inl i)), Sum.inl (Sum.inl (Sum.inl a)) => A a i
  | Sum.inr (Sum.inr (Sum.inl i)), Sum.inl (Sum.inl (Sum.inr j)) => -D i j
  | Sum.inr (Sum.inr (Sum.inl _)), Sum.inr () => -1
  | Sum.inr (Sum.inr (Sum.inl _)), _ => 0
  | Sum.inr (Sum.inr (Sum.inr i)), Sum.inl (Sum.inl (Sum.inl a)) => -A a i
  | Sum.inr (Sum.inr (Sum.inr i)), Sum.inl (Sum.inl (Sum.inr j)) => D i j
  | Sum.inr (Sum.inr (Sum.inr _)), Sum.inr () => -1
  | Sum.inr (Sum.inr (Sum.inr _)), _ => 0

private def sysBG (c : n → ℚ) : SysIneqRow n k → ℚ
  | Sum.inr (Sum.inl (Sum.inl ())) => 1
  | Sum.inr (Sum.inr (Sum.inl i)) => -c i
  | Sum.inr (Sum.inr (Sum.inr i)) => c i
  | _ => 0

private def packVar {R : Type*}
    (y : m → R) (w : k → R) (p q : n → R) (r : R) : SysVar m n k → R
  | Sum.inl (Sum.inl (Sum.inl a)) => y a
  | Sum.inl (Sum.inl (Sum.inr j)) => w j
  | Sum.inl (Sum.inr (Sum.inl i)) => p i
  | Sum.inl (Sum.inr (Sum.inr i)) => q i
  | Sum.inr () => r

/-- Each cone orbit problem with rational data has a rational primal and dual certificate. -/
theorem exists_rational_certificate [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℚ) (c : n → ℚ) (D : Matrix n k ℚ) :
    ∃ (y : m → ℚ) (w : k → ℚ) (z : n → ℚ) (r : ℚ),
      checkCertificate A c D y w z r = true := by
  classical
  let AR : Matrix m n ℝ := RationalOrbit.castMatrix A
  let cR : n → ℝ := RationalOrbit.castVec c
  let DR : Matrix n k ℝ := RationalOrbit.castMatrix D
  obtain ⟨yR, wR, zR, hwR, hzR_ker, hzR_cone, hzR_l1, heqR⟩ :=
    OrbitCone.exists_minimax_witnesses AR cR DR
  let pR : n → ℝ := fun i => max (zR i) 0
  let qR : n → ℝ := fun i => max (-zR i) 0
  let rR : ℝ := cR ⬝ᵥ zR
  have hpR_nn : ∀ i : n, 0 ≤ pR i := fun i => le_max_right _ _
  have hqR_nn : ∀ i : n, 0 ≤ qR i := fun i => le_max_right _ _
  have hpq_sub : pR - qR = zR := by
    funext i
    dsimp only [Pi.sub_apply, pR, qR]
    rcases le_total 0 (zR i) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  have hpq_abs : ∀ i : n, pR i + qR i = |zR i| := by
    intro i
    dsimp only [pR, qR]
    rcases le_total 0 (zR i) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]
  have hrR_nn : 0 ≤ rR := by
    dsimp only [rR]
    rw [← heqR]
    exact norm_nonneg _
  have hresR_le : ∀ i : n, |EqualityOrbit.reweight AR cR yR i - (DR *ᵥ wR) i| ≤ rR := by
    intro i
    dsimp only [rR]
    rw [← heqR, ← Real.norm_eq_abs]
    exact norm_le_pi_norm (EqualityOrbit.reweight AR cR yR - DR *ᵥ wR) i
  let xR : SysVar m n k → ℝ := packVar yR wR pR qR rR
  have hreal_sys :
      RationalOrbit.castMatrix (sysE A c (k := k)) *ᵥ xR =
          RationalOrbit.castVec (sysBE (m := m)) ∧
        ∀ row : SysIneqRow n k,
          (RationalOrbit.castMatrix (sysG A D) *ᵥ xR) row ≤ (sysBG (k := k) c row : ℝ) := by
    constructor
    · funext row
      rcases row with a | ⟨⟩
      · have hker_a := congrFun hzR_ker a
        rw [← hpq_sub] at hker_a
        simp only [sysE, sysBE, xR, packVar, RationalOrbit.castMatrix, RationalOrbit.castVec,
          Matrix.mulVec, dotProduct, Matrix.map_apply, Fintype.sum_sum_type, Fintype.sum_unique,
          Rat.cast_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero, Rat.cast_neg,
          neg_mul]
        have hrew :
            (∑ i : n, (A a i : ℝ) * pR i) + ∑ i : n, -((A a i : ℝ) * qR i) =
              ∑ i : n, (A a i : ℝ) * (pR i - qR i) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hrew]
        exact hker_a
      · simp only [sysE, sysBE, xR, packVar, RationalOrbit.castMatrix, RationalOrbit.castVec,
          Matrix.mulVec, dotProduct, Matrix.map_apply, Fintype.sum_sum_type, Fintype.sum_unique,
          Rat.cast_zero, zero_mul, Finset.sum_const_zero, zero_add, Rat.cast_neg, Rat.cast_one,
          neg_mul, one_mul]
        have hrew :
            (∑ i : n, (c i : ℝ) * pR i) + ∑ i : n, -((c i : ℝ) * qR i) = cR ⬝ᵥ zR := by
          rw [← hpq_sub, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [cR, RationalOrbit.castVec, Pi.sub_apply]
          ring
        rw [hrew]
        dsimp only [rR]
        ring
    · intro row
      rcases row with ((j | ⟨⟩) | (i | i)) | ((⟨⟩ | j) | (i | i))
      · simp only [sysG, sysBG, xR, packVar, RationalOrbit.castMatrix, Matrix.mulVec, dotProduct,
          Matrix.map_apply, Fintype.sum_sum_type, Fintype.sum_unique, Rat.cast_zero, zero_mul,
          Finset.sum_const_zero, zero_add, add_zero, apply_ite, Rat.cast_neg, Rat.cast_one,
          ite_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, neg_mul, one_mul]
        linarith [hwR j]
      · simp only [sysG, sysBG, xR, packVar, RationalOrbit.castMatrix, Matrix.mulVec, dotProduct,
          Matrix.map_apply, Fintype.sum_sum_type, Fintype.sum_unique, Rat.cast_zero, zero_mul,
          Finset.sum_const_zero, zero_add, Rat.cast_neg, Rat.cast_one, neg_mul, one_mul]
        linarith [hrR_nn]
      · simp only [sysG, sysBG, xR, packVar, RationalOrbit.castMatrix, Matrix.mulVec, dotProduct,
          Matrix.map_apply, Fintype.sum_sum_type, Fintype.sum_unique, Rat.cast_zero, zero_mul,
          Finset.sum_const_zero, zero_add, add_zero, apply_ite, Rat.cast_neg, Rat.cast_one,
          ite_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, neg_mul, one_mul]
        linarith [hpR_nn i]
      · simp only [sysG, sysBG, xR, packVar, RationalOrbit.castMatrix, Matrix.mulVec, dotProduct,
          Matrix.map_apply, Fintype.sum_sum_type, Fintype.sum_unique, Rat.cast_zero, zero_mul,
          Finset.sum_const_zero, zero_add, add_zero, apply_ite, Rat.cast_neg, Rat.cast_one,
          ite_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, neg_mul, one_mul]
        linarith [hqR_nn i]
      · simp only [sysG, sysBG, xR, packVar, RationalOrbit.castMatrix, Matrix.mulVec, dotProduct,
          Matrix.map_apply, Fintype.sum_sum_type, Fintype.sum_unique, Rat.cast_zero, zero_mul,
          Finset.sum_const_zero, zero_add, add_zero, Rat.cast_one, one_mul]
        rw [← Finset.sum_add_distrib]
        have hsum_eq : (∑ i : n, (pR i + qR i)) = ∑ i : n, |zR i| :=
          Finset.sum_congr rfl fun i _ => hpq_abs i
        rw [hsum_eq]
        exact hzR_l1
      · simp only [sysG, sysBG, xR, packVar, RationalOrbit.castMatrix, Matrix.mulVec, dotProduct,
          Matrix.map_apply, Fintype.sum_sum_type, Fintype.sum_unique, Rat.cast_zero, zero_mul,
          Finset.sum_const_zero, zero_add, add_zero, Rat.cast_neg, neg_mul]
        have hrew :
            (∑ i : n, (D i j : ℝ) * pR i) + ∑ i : n, -((D i j : ℝ) * qR i) =
              (DRᵀ *ᵥ zR) j := by
          rw [← hpq_sub, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [DR, RationalOrbit.castMatrix, Matrix.transpose_apply, Matrix.map_apply,
            Pi.sub_apply]
          ring
        rw [hrew]
        exact hzR_cone j
      · simp only [sysG, sysBG, xR, packVar, RationalOrbit.castMatrix, Matrix.mulVec, dotProduct,
          Matrix.map_apply, Fintype.sum_sum_type, Fintype.sum_unique, Rat.cast_zero, zero_mul,
          Finset.sum_const_zero, add_zero, Rat.cast_neg, Rat.cast_one, neg_mul, one_mul]
        have hle : EqualityOrbit.reweight AR cR yR i - (DR *ᵥ wR) i ≤ rR :=
          (abs_le.mp (hresR_le i)).2
        have hrew :
            (∑ a : m, (A a i : ℝ) * yR a) + (∑ j : k, -((D i j : ℝ) * wR j)) + -rR =
              EqualityOrbit.reweight AR cR yR i - (DR *ᵥ wR) i - (c i : ℝ) - rR := by
          simp only [EqualityOrbit.reweight, Pi.add_apply, cR, RationalOrbit.castVec, AR, DR,
            RationalOrbit.castMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
            Matrix.map_apply, Finset.sum_neg_distrib]
          ring
        rw [hrew]
        linarith
      · simp only [sysG, sysBG, xR, packVar, RationalOrbit.castMatrix, Matrix.mulVec, dotProduct,
          Matrix.map_apply, Fintype.sum_sum_type, Fintype.sum_unique, Rat.cast_zero, zero_mul,
          Finset.sum_const_zero, add_zero, Rat.cast_neg, Rat.cast_one, neg_mul, one_mul]
        have hle : -rR ≤ EqualityOrbit.reweight AR cR yR i - (DR *ᵥ wR) i :=
          (abs_le.mp (hresR_le i)).1
        have hrew :
            (∑ a : m, -((A a i : ℝ) * yR a)) + (∑ j : k, (D i j : ℝ) * wR j) + -rR =
              -(EqualityOrbit.reweight AR cR yR i - (DR *ᵥ wR) i) + (c i : ℝ) - rR := by
          simp only [EqualityOrbit.reweight, Pi.add_apply, cR, RationalOrbit.castVec, AR, DR,
            RationalOrbit.castMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
            Matrix.map_apply, Finset.sum_neg_distrib]
          ring
        rw [hrew]
        linarith
  obtain ⟨xQ, hxQ_eq, hxQ_le⟩ :=
    exists_rat_mulVec_eq_and_le (sysE A c (k := k)) (sysBE (m := m))
      (sysG A D) (sysBG (k := k) c) ⟨xR, hreal_sys⟩
  let yQ : m → ℚ := fun a => xQ (Sum.inl (Sum.inl (Sum.inl a)))
  let wQ : k → ℚ := fun j => xQ (Sum.inl (Sum.inl (Sum.inr j)))
  let pQ : n → ℚ := fun i => xQ (Sum.inl (Sum.inr (Sum.inl i)))
  let qQ : n → ℚ := fun i => xQ (Sum.inl (Sum.inr (Sum.inr i)))
  let rQ : ℚ := xQ (Sum.inr ())
  let zQ : n → ℚ := pQ - qQ
  have hwQ : ∀ j : k, 0 ≤ wQ j := by
    intro j
    have h := hxQ_le (Sum.inl (Sum.inl (Sum.inl j)))
    simp only [sysG, sysBG, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
      zero_mul, Finset.sum_const_zero, zero_add, add_zero, ite_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, neg_mul, one_mul] at h
    dsimp only [wQ]
    linarith
  have hrQ : 0 ≤ rQ := by
    have h := hxQ_le (Sum.inl (Sum.inl (Sum.inr ())))
    simp only [sysG, sysBG, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
      zero_mul, Finset.sum_const_zero, zero_add, neg_mul, one_mul] at h
    dsimp only [rQ]
    linarith
  have hpQ_nn : ∀ i : n, 0 ≤ pQ i := by
    intro i
    have h := hxQ_le (Sum.inl (Sum.inr (Sum.inl i)))
    simp only [sysG, sysBG, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
      zero_mul, Finset.sum_const_zero, zero_add, add_zero, ite_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, neg_mul, one_mul] at h
    dsimp only [pQ]
    linarith
  have hqQ_nn : ∀ i : n, 0 ≤ qQ i := by
    intro i
    have h := hxQ_le (Sum.inl (Sum.inr (Sum.inr i)))
    simp only [sysG, sysBG, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
      zero_mul, Finset.sum_const_zero, zero_add, add_zero, ite_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, neg_mul, one_mul] at h
    dsimp only [qQ]
    linarith
  have hl1Q : ∑ i : n, |zQ i| ≤ 1 := by
    have h := hxQ_le (Sum.inr (Sum.inl (Sum.inl ())))
    simp only [sysG, sysBG, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
      zero_mul, Finset.sum_const_zero, zero_add, add_zero, one_mul] at h
    calc
      ∑ i : n, |zQ i| = ∑ i : n, |pQ i - qQ i| := rfl
      _ ≤ ∑ i : n, (pQ i + qQ i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_le]
          constructor <;> linarith [hpQ_nn i, hqQ_nn i]
      _ = (∑ i : n, pQ i) + ∑ i : n, qQ i := Finset.sum_add_distrib
      _ ≤ 1 := h
  have hkerQ : A *ᵥ zQ = 0 := by
    funext a
    have h := congrFun hxQ_eq (Sum.inl a)
    simp only [sysE, sysBE, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
      zero_mul, Finset.sum_const_zero, zero_add, add_zero, neg_mul] at h
    change ∑ i : n, A a i * (pQ i - qQ i) = 0
    have hrew :
        (∑ i : n, A a i * (pQ i - qQ i)) =
          (∑ i : n, A a i * pQ i) + ∑ i : n, -(A a i * qQ i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrew]
    exact h
  have hconeQ : ∀ j : k, (Dᵀ *ᵥ zQ) j ≤ 0 := by
    intro j
    have h := hxQ_le (Sum.inr (Sum.inl (Sum.inr j)))
    simp only [sysG, sysBG, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
      zero_mul, Finset.sum_const_zero, zero_add, add_zero, neg_mul] at h
    change ∑ i : n, D i j * (pQ i - qQ i) ≤ 0
    have hrew :
        (∑ i : n, D i j * (pQ i - qQ i)) =
          (∑ i : n, D i j * pQ i) + ∑ i : n, -(D i j * qQ i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrew]
    exact h
  have hdotQ : c ⬝ᵥ zQ = rQ := by
    have h := congrFun hxQ_eq (Sum.inr ())
    simp only [sysE, sysBE, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
      zero_mul, Finset.sum_const_zero, zero_add, neg_mul, one_mul] at h
    have hrew :
        c ⬝ᵥ zQ = (∑ i : n, c i * pQ i) + ∑ i : n, -(c i * qQ i) := by
      change ∑ i : n, c i * (pQ i - qQ i) = _
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrew]
    dsimp only [pQ, qQ, rQ]
    linarith
  have hresQ : ∀ i : n, |residualQ A c D yQ wQ i| ≤ rQ := by
    intro i
    have hup := hxQ_le (Sum.inr (Sum.inr (Sum.inl i)))
    have hlo := hxQ_le (Sum.inr (Sum.inr (Sum.inr i)))
    simp only [sysG, sysBG, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
      zero_mul, Finset.sum_const_zero, add_zero, neg_mul, one_mul] at hup hlo
    have hres_i :
        residualQ A c D yQ wQ i =
          c i + (∑ a : m, A a i * yQ a) - ∑ j : k, D i j * wQ j := by
      simp [residualQ, RationalOrbit.reweightQ, Matrix.mulVec, dotProduct]
    have hneg_w : (∑ j : k, -(D i j * wQ j)) = -(∑ j : k, D i j * wQ j) := Finset.sum_neg_distrib
    have hneg_y : (∑ a : m, -(A a i * yQ a)) = -(∑ a : m, A a i * yQ a) := Finset.sum_neg_distrib
    rw [abs_le, hres_i]
    dsimp only [yQ, wQ, rQ] at hup hlo hneg_w hneg_y ⊢
    constructor <;> linarith
  refine ⟨yQ, wQ, zQ, rQ, ?_⟩
  rw [checkCertificate_eq_true_iff]
  exact ⟨hrQ, hwQ, hresQ, hkerQ, hconeQ, hl1Q, hdotQ⟩

/-- Each cone orbit problem with rational data has rational certificates that give the exact real optimum.
The generator weights are nonnegative. -/
theorem rational_cone_minimax [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℚ) (c : n → ℚ) (D : Matrix n k ℚ) :
    ∃ (y : m → ℚ) (w : k → ℚ) (z : n → ℚ) (r : ℚ),
      checkCertificate A c D y w z r = true ∧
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
      (∀ j : k, 0 < w j → (Dᵀ *ᵥ z) j = 0) := by
  obtain ⟨y, w, z, r, hcert⟩ := exists_rational_certificate A c D
  obtain ⟨_, hw, _, _, _, _, _⟩ := (checkCertificate_eq_true_iff A c D y w z r).mp hcert
  obtain ⟨_, hnorm_eq, hdot_eq, _, _, hinf, hsup, hcomp⟩ :=
    certificate_exact_minimax A c D y w z r hcert
  exact ⟨y, w, z, r, hcert, hw, hnorm_eq, hdot_eq, hinf, hsup, hcomp⟩

end RationalExistence

section ZeroDistance

variable {m n k : Type*}

/-- The zero certificate accepts `(y, w)` if and only if `w` is nonnegative and `residualQ A c D y w = 0`. -/
theorem checkCertificate_zero_iff [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℚ) (c : n → ℚ) (D : Matrix n k ℚ)
    (y : m → ℚ) (w : k → ℚ) :
    checkCertificate A c D y w 0 0 = true ↔
      (∀ j : k, 0 ≤ w j) ∧ residualQ A c D y w = 0 := by
  rw [checkCertificate_eq_true_iff]
  constructor
  · rintro ⟨_, hw, hres, _, _, _, _⟩
    refine ⟨hw, ?_⟩
    funext i
    exact abs_nonpos_iff.mp (hres i)
  · rintro ⟨hw, hres⟩
    refine ⟨le_rfl, hw, ?_, Matrix.mulVec_zero A, ?_, by simp, by simp⟩
    · intro i
      simp [hres]
    · intro j
      simp

/-- The minimax distance on the real cone is zero if and only if `c` is a rational cone sum plus an equality shift. -/
theorem zero_distance_iff_rational_membership [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℚ) (c : n → ℚ) (D : Matrix n k ℚ) :
    sInf { v : ℝ | ∃ (y : m → ℝ) (w : k → ℝ),
        (∀ j : k, 0 ≤ w j) ∧
        v = ‖EqualityOrbit.reweight (RationalOrbit.castMatrix A) (RationalOrbit.castVec c) y -
          RationalOrbit.castMatrix D *ᵥ w‖ } = 0 ↔
      ∃ (y : m → ℚ) (w : k → ℚ), (∀ j : k, 0 ≤ w j) ∧ c = D *ᵥ w + Aᵀ *ᵥ y := by
  constructor
  · intro hinf0
    obtain ⟨y, w, z, r, hcert, hw, _, _, hinf, _, _⟩ := rational_cone_minimax A c D
    have hr0 : r = 0 := by
      apply Rat.cast_injective (α := ℝ)
      rw [← hinf, hinf0, Rat.cast_zero]
    subst hr0
    obtain ⟨_, _, hres, _, _, _, _⟩ := (checkCertificate_eq_true_iff A c D y w z 0).mp hcert
    refine ⟨-y, w, hw, ?_⟩
    funext i
    have h0 : residualQ A c D y w i = 0 := abs_nonpos_iff.mp (hres i)
    simp only [residualQ, RationalOrbit.reweightQ, Pi.sub_apply, Pi.add_apply] at h0
    simp only [Matrix.mulVec_neg, Pi.add_apply, Pi.neg_apply]
    linarith
  · rintro ⟨y, w, hw, hc⟩
    have hres0 : residualQ A c D (-y) w = 0 := by
      funext i
      have hci := congrFun hc i
      simp only [residualQ, RationalOrbit.reweightQ, Matrix.mulVec_neg, Pi.sub_apply, Pi.add_apply,
        Pi.neg_apply, Pi.zero_apply] at hci ⊢
      linarith
    have hcert : checkCertificate A c D (-y) w 0 0 = true :=
      (checkCertificate_zero_iff A c D (-y) w).mpr ⟨hw, hres0⟩
    obtain ⟨_, _, _, _, _, hinf, _, _⟩ := certificate_exact_minimax A c D (-y) w 0 0 hcert
    simpa using hinf

/-- Rational membership in the cone plus equality shifts is equivalent to real membership. -/
theorem rational_membership_iff_real_membership [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℚ) (c : n → ℚ) (D : Matrix n k ℚ) :
    (∃ (y : m → ℚ) (w : k → ℚ), (∀ j : k, 0 ≤ w j) ∧ c = D *ᵥ w + Aᵀ *ᵥ y) ↔
      ∃ (y : m → ℝ) (w : k → ℝ),
        (∀ j : k, 0 ≤ w j) ∧
        RationalOrbit.castVec c =
          RationalOrbit.castMatrix D *ᵥ w + (RationalOrbit.castMatrix A)ᵀ *ᵥ y := by
  rw [← zero_distance_iff_rational_membership]
  constructor
  · intro hinf0
    obtain ⟨y, w, hw, hc⟩ := (zero_distance_iff_rational_membership A c D).mp hinf0
    refine ⟨RationalOrbit.castVec y, RationalOrbit.castVec w, ?_, ?_⟩
    · intro j
      unfold RationalOrbit.castVec
      exact_mod_cast hw j
    · funext i
      have hci := congrFun hc i
      have hcast := congrArg ((↑) : ℚ → ℝ) hci
      simp only [RationalOrbit.castVec, RationalOrbit.castMatrix, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Matrix.map_apply, Pi.add_apply] at hcast ⊢
      simpa using hcast
  · rintro ⟨y, w, hw, hc⟩
    have hnorm0 :
        ‖EqualityOrbit.reweight (RationalOrbit.castMatrix A) (RationalOrbit.castVec c) (-y) -
          RationalOrbit.castMatrix D *ᵥ w‖ = 0 := by
      have hzero :
          EqualityOrbit.reweight (RationalOrbit.castMatrix A) (RationalOrbit.castVec c) (-y) -
            RationalOrbit.castMatrix D *ᵥ w = 0 := by
        funext i
        have hci := congrFun hc i
        simp only [EqualityOrbit.reweight, Matrix.mulVec_neg, Pi.sub_apply, Pi.add_apply,
          Pi.neg_apply, Pi.zero_apply] at hci ⊢
        linarith
      rw [hzero, norm_zero]
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨0, ?_⟩ ⟨-y, w, hw, hnorm0.symm⟩
      rintro v ⟨y', w', _, rfl⟩
      exact norm_nonneg _
    · refine le_csInf ⟨0, -y, w, hw, hnorm0.symm⟩ ?_
      rintro v ⟨y', w', _, rfl⟩
      exact norm_nonneg _

/-- A vector `c` is in the rational cone plus equality shifts if and only if `c ⬝ᵥ z ≤ 0` for all feasible rational dual vectors. -/
theorem rational_membership_iff_dual_nonpos [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℚ) (c : n → ℚ) (D : Matrix n k ℚ) :
    (∃ (y : m → ℚ) (w : k → ℚ), (∀ j : k, 0 ≤ w j) ∧ c = D *ᵥ w + Aᵀ *ᵥ y) ↔
      ∀ z : n → ℚ, A *ᵥ z = 0 → (∀ j : k, (Dᵀ *ᵥ z) j ≤ 0) → c ⬝ᵥ z ≤ 0 := by
  constructor
  · rintro ⟨y, w, hw, hc⟩ z hz_ker hz_cone
    rw [hc, add_dotProduct]
    have hD : (D *ᵥ w) ⬝ᵥ z = w ⬝ᵥ (Dᵀ *ᵥ z) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    have hA : (Aᵀ *ᵥ y) ⬝ᵥ z = y ⬝ᵥ (A *ᵥ z) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hD, hA, hz_ker, dotProduct_zero, add_zero]
    exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hw j) (hz_cone j)
  · intro hdual
    obtain ⟨y, w, z, r, hcert⟩ := exists_rational_certificate A c D
    obtain ⟨hr, hw, hres, hker, hcone, _, hdot⟩ :=
      (checkCertificate_eq_true_iff A c D y w z r).mp hcert
    have hle0 : r ≤ 0 := by
      rw [← hdot]
      exact hdual z hker hcone
    have hr0 : r = 0 := le_antisymm hle0 hr
    subst hr0
    refine ⟨-y, w, hw, ?_⟩
    funext i
    have h0 : residualQ A c D y w i = 0 := abs_nonpos_iff.mp (hres i)
    simp only [residualQ, RationalOrbit.reweightQ, Pi.sub_apply, Pi.add_apply] at h0
    simp only [Matrix.mulVec_neg, Pi.add_apply, Pi.neg_apply]
    linarith

/-- A rational separator exists if and only if `c` is absent from the cone plus equality shifts. Its ℓ₁ norm is at most one. -/
theorem rational_cone_farkas [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℚ) (c : n → ℚ) (D : Matrix n k ℚ) :
    ¬ (∃ (y : m → ℚ) (w : k → ℚ), (∀ j : k, 0 ≤ w j) ∧ c = D *ᵥ w + Aᵀ *ᵥ y) ↔
      ∃ z : n → ℚ, A *ᵥ z = 0 ∧ (∀ j : k, (Dᵀ *ᵥ z) j ≤ 0) ∧ (∑ i : n, |z i| ≤ 1) ∧ 0 < c ⬝ᵥ z := by
  constructor
  · intro hnot
    obtain ⟨y, w, z, r, hcert⟩ := exists_rational_certificate A c D
    obtain ⟨hr, hw, hres, hker, hcone, hl1, hdot⟩ :=
      (checkCertificate_eq_true_iff A c D y w z r).mp hcert
    have hr_pos : 0 < r := by
      refine lt_of_le_of_ne hr ?_
      intro hr0
      have hr0' : r = 0 := hr0.symm
      subst hr0'
      apply hnot
      refine ⟨-y, w, hw, ?_⟩
      funext i
      have h0 : residualQ A c D y w i = 0 := abs_nonpos_iff.mp (hres i)
      simp only [residualQ, RationalOrbit.reweightQ, Pi.sub_apply, Pi.add_apply] at h0
      simp only [Matrix.mulVec_neg, Pi.add_apply, Pi.neg_apply]
      linarith
    exact ⟨z, hker, hcone, hl1, by rwa [hdot]⟩
  · rintro ⟨z, hker, hcone, _, hpos⟩ hmem
    have hle := (rational_membership_iff_dual_nonpos A c D).mp hmem z hker hcone
    linarith

end ZeroDistance

section ConcreteExample

/-- Rational equality matrix for the example. -/
def exampleA : Matrix (Fin 1) (Fin 3) ℚ :=
  !![1, 1, 1]

/-- Rational cost vector for the example. -/
def exampleC : Fin 3 → ℚ :=
  ![3, 0, 2]

/-- Rational surrogate dictionary for the example. -/
def exampleD : Matrix (Fin 3) (Fin 2) ℚ :=
  !![1, 0; 0, 1; 0, 0]

/-- Rational equality potential for the example. -/
def exampleY : Fin 1 → ℚ :=
  ![-1]

/-- Nonnegative generator weights for the example. -/
def exampleW : Fin 2 → ℚ :=
  ![2, 0]

/-- Rational dual witness for the example. -/
def exampleZ : Fin 3 → ℚ :=
  ![0, -1 / 2, 1 / 2]

/-- Exact minimax radius for the example. -/
def exampleR : ℚ :=
  1

#guard checkCertificate exampleA exampleC exampleD exampleY exampleW exampleZ exampleR = true
#guard checkCertificate exampleA exampleC exampleD exampleY exampleW exampleZ (1 / 2) = false
#guard checkCertificate exampleA exampleC exampleD exampleY ![-1, 0] exampleZ exampleR = false
#guard checkCertificate exampleA exampleC exampleD exampleY ![0, 0] exampleZ exampleR = false

/-- Pure rational arithmetic shows that `1` is the exact optimum of the real cone problem for the example. -/
theorem example_exact_optimum :
    sInf { v : ℝ | ∃ (y' : Fin 1 → ℝ) (w' : Fin 2 → ℝ),
      (∀ j : Fin 2, 0 ≤ w' j) ∧
      v = ‖EqualityOrbit.reweight (RationalOrbit.castMatrix exampleA)
          (RationalOrbit.castVec exampleC) y' -
        RationalOrbit.castMatrix exampleD *ᵥ w'‖ } = (1 : ℝ) ∧
    sSup { v : ℝ | ∃ z' : Fin 3 → ℝ,
      RationalOrbit.castMatrix exampleA *ᵥ z' = 0 ∧
      (∀ j : Fin 2, ((RationalOrbit.castMatrix exampleD)ᵀ *ᵥ z') j ≤ 0) ∧
      (∑ i : Fin 3, |z' i| ≤ 1) ∧
      v = RationalOrbit.castVec exampleC ⬝ᵥ z' } = (1 : ℝ) := by
  have hcert :
      checkCertificate exampleA exampleC exampleD exampleY exampleW exampleZ exampleR = true := by
    rw [checkCertificate_eq_true_iff]
    refine ⟨by norm_num [exampleR], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      fin_cases j <;> norm_num [exampleW]
    · intro i
      fin_cases i <;>
        (simp only [residualQ, RationalOrbit.reweightQ, Pi.sub_apply, Pi.add_apply, Matrix.mulVec,
          dotProduct, Matrix.transpose_apply, Fin.sum_univ_one, Fin.sum_univ_two];
          simp [exampleA, exampleC, exampleD, exampleY, exampleW, exampleR, abs_eq_max_neg];
          try norm_num)
    · funext a
      fin_cases a
      simp [exampleA, exampleZ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      norm_num
    · intro j
      fin_cases j <;>
        (simp [exampleD, exampleZ, Matrix.mulVec, dotProduct, Fin.sum_univ_three];
          try norm_num)
    · simp [exampleZ, Fin.sum_univ_three, abs_eq_max_neg]
      norm_num
    · simp [exampleC, exampleZ, exampleR, dotProduct, Fin.sum_univ_three]
  obtain ⟨_, _, _, _, _, hinf, hsup, _⟩ :=
    certificate_exact_minimax exampleA exampleC exampleD exampleY exampleW exampleZ exampleR hcert
  have hr : (exampleR : ℝ) = (1 : ℝ) := by
    norm_num [exampleR]
  rw [hr] at hinf hsup
  exact ⟨hinf, hsup⟩

end ConcreteExample

end RationalCone

#print axioms RationalCone.checkCertificate_eq_true_iff
#print axioms RationalCone.certificate_exact_minimax
#print axioms RationalCone.exists_rat_mulVec_le
#print axioms RationalCone.exists_rat_mulVec_eq_and_le
#print axioms RationalCone.exists_rational_certificate
#print axioms RationalCone.rational_cone_minimax
#print axioms RationalCone.checkCertificate_zero_iff
#print axioms RationalCone.zero_distance_iff_rational_membership
#print axioms RationalCone.rational_membership_iff_real_membership
#print axioms RationalCone.rational_membership_iff_dual_nonpos
#print axioms RationalCone.rational_cone_farkas
#print axioms RationalCone.example_exact_optimum
