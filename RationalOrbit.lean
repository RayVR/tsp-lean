import OrbitCircuit

open scoped BigOperators Matrix

namespace RationalOrbit

section Certificate

variable {i j : Type*}

/-- Cast a rational matrix to a real matrix for each entry. -/
def castMatrix (A : Matrix i j ℚ) : Matrix i j ℝ :=
  A.map ((↑) : ℚ → ℝ)

/-- Cast a rational vector to a real vector for each entry. -/
def castVec (v : i → ℚ) : i → ℝ :=
  fun k => (v k : ℝ)

/-- Shift a rational cost vector by `Aᵀ *ᵥ y`. -/
def reweightQ [Fintype i] (A : Matrix i j ℚ) (c : j → ℚ) (y : i → ℚ) : j → ℚ :=
  c + Aᵀ *ᵥ y

/-- Decidable conditions for a rational minimax witness. -/
def checkCertificate [Fintype i] [Fintype j]
    (A : Matrix i j ℚ) (c : j → ℚ) (y : i → ℚ) (z : j → ℚ) (r : ℚ) : Bool :=
  decide (0 ≤ r) &&
  decide (∀ k : j, |reweightQ A c y k| ≤ r) &&
  decide (∀ k : i, (A *ᵥ z) k = 0) &&
  decide (∑ k : j, |z k| ≤ 1) &&
  decide (c ⬝ᵥ z = r)

/-- The Boolean certificate accepts a witness if and only if all five rational conditions are true. -/
theorem checkCertificate_eq_true_iff [Fintype i] [Fintype j]
    (A : Matrix i j ℚ) (c : j → ℚ) (y : i → ℚ) (z : j → ℚ) (r : ℚ) :
    checkCertificate A c y z r = true ↔
      0 ≤ r ∧
      (∀ k : j, |reweightQ A c y k| ≤ r) ∧
      A *ᵥ z = 0 ∧
      (∑ k : j, |z k| ≤ 1) ∧
      c ⬝ᵥ z = r := by
  simp only [checkCertificate, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  constructor
  · rintro ⟨hr, hrew, hker, hl1, hdot⟩
    exact ⟨hr, hrew, funext hker, hl1, hdot⟩
  · rintro ⟨hr, hrew, hker, hl1, hdot⟩
    exact ⟨hr, hrew, fun k => congrFun hker k, hl1, hdot⟩

private lemma castVec_mulVec [Fintype j] (A : Matrix i j ℚ) (z : j → ℚ) :
    castVec (A *ᵥ z) = castMatrix A *ᵥ castVec z := by
  funext a
  simp [castVec, castMatrix, Matrix.mulVec, dotProduct]

private lemma castVec_reweightQ [Fintype i] (A : Matrix i j ℚ) (c : j → ℚ) (y : i → ℚ) :
    castVec (reweightQ A c y) =
      EqualityOrbit.reweight (castMatrix A) (castVec c) (castVec y) := by
  funext b
  simp [castVec, castMatrix, reweightQ, EqualityOrbit.reweight, Matrix.mulVec, dotProduct]

private lemma cast_dotProduct [Fintype j] (c z : j → ℚ) :
    ((c ⬝ᵥ z : ℚ) : ℝ) = castVec c ⬝ᵥ castVec z := by
  simp [castVec, dotProduct]

private lemma cast_sum_abs [Fintype j] (z : j → ℚ) :
    ((∑ k : j, |z k| : ℚ) : ℝ) = ∑ k : j, |castVec z k| := by
  simp [castVec]

/-- An accepted rational witness certifies the real minimax value `r`. A dual vector attains the same value. -/
theorem certificate_exact_minimax [Fintype i] [Fintype j]
    (A : Matrix i j ℚ) (c : j → ℚ) (y : i → ℚ) (z : j → ℚ) (r : ℚ)
    (hcert : checkCertificate A c y z r = true) :
    ‖EqualityOrbit.reweight (castMatrix A) (castVec c) (castVec y)‖ = (r : ℝ) ∧
    castVec c ⬝ᵥ castVec z = (r : ℝ) ∧
    (∀ y' : i → ℝ, (r : ℝ) ≤ ‖EqualityOrbit.reweight (castMatrix A) (castVec c) y'‖) ∧
    (∀ z' : j → ℝ, castMatrix A *ᵥ z' = 0 → (∑ k : j, |z' k| ≤ 1) →
      castVec c ⬝ᵥ z' ≤ (r : ℝ)) ∧
    (⨅ y' : i → ℝ, ‖EqualityOrbit.reweight (castMatrix A) (castVec c) y'‖) = (r : ℝ) ∧
    sSup { v : ℝ | ∃ z' : j → ℝ,
      castMatrix A *ᵥ z' = 0 ∧ (∑ k : j, |z' k| ≤ 1) ∧ v = castVec c ⬝ᵥ z' } = (r : ℝ) := by
  obtain ⟨hr, hrew, hker, hl1, hdot⟩ := (checkCertificate_eq_true_iff A c y z r).mp hcert
  have hrR : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hkerR : castMatrix A *ᵥ castVec z = 0 := by
    rw [← castVec_mulVec, hker]
    funext a
    simp [castVec]
  have hl1R : ∑ k : j, |castVec z k| ≤ 1 := by
    rw [← cast_sum_abs]
    exact_mod_cast hl1
  have hdotR : castVec c ⬝ᵥ castVec z = (r : ℝ) := by
    rw [← cast_dotProduct, hdot]
  have hnorm_le : ‖EqualityOrbit.reweight (castMatrix A) (castVec c) (castVec y)‖ ≤ (r : ℝ) := by
    rw [pi_norm_le_iff_of_nonneg hrR]
    intro k
    rw [← castVec_reweightQ, Real.norm_eq_abs]
    have hk : (|reweightQ A c y k| : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrew k
    simpa [castVec] using hk
  have hnorm_ge : (r : ℝ) ≤ ‖EqualityOrbit.reweight (castMatrix A) (castVec c) (castVec y)‖ := by
    rw [← hdotR]
    exact OrbitMinimax.weak_duality (castMatrix A) (castVec c) (castVec y) (castVec z) hkerR hl1R
  have hnorm_eq : ‖EqualityOrbit.reweight (castMatrix A) (castVec c) (castVec y)‖ = (r : ℝ) :=
    le_antisymm hnorm_le hnorm_ge
  have hmin : ∀ y' : i → ℝ, (r : ℝ) ≤ ‖EqualityOrbit.reweight (castMatrix A) (castVec c) y'‖ := by
    intro y'
    rw [← hdotR]
    exact OrbitMinimax.weak_duality (castMatrix A) (castVec c) y' (castVec z) hkerR hl1R
  have hmax : ∀ z' : j → ℝ, castMatrix A *ᵥ z' = 0 → (∑ k : j, |z' k| ≤ 1) →
      castVec c ⬝ᵥ z' ≤ (r : ℝ) := by
    intro z' hz'_ker hz'_l1
    rw [← hnorm_eq]
    exact OrbitMinimax.weak_duality (castMatrix A) (castVec c) (castVec y) z' hz'_ker hz'_l1
  have hinf : (⨅ y' : i → ℝ, ‖EqualityOrbit.reweight (castMatrix A) (castVec c) y'‖) = (r : ℝ) := by
    refine le_antisymm ?_ (le_ciInf hmin)
    rw [← hnorm_eq]
    exact ciInf_le ⟨0, fun _ ⟨_, h⟩ => h ▸ norm_nonneg _⟩ (castVec y)
  have hsup :
      sSup { v : ℝ | ∃ z' : j → ℝ,
        castMatrix A *ᵥ z' = 0 ∧ (∑ k : j, |z' k| ≤ 1) ∧ v = castVec c ⬝ᵥ z' } = (r : ℝ) := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨(r : ℝ), castVec z, hkerR, hl1R, hdotR.symm⟩ ?_
      rintro v ⟨z', hz'_ker, hz'_l1, rfl⟩
      exact hmax z' hz'_ker hz'_l1
    · refine le_csSup ?_ ⟨castVec z, hkerR, hl1R, hdotR.symm⟩
      refine ⟨(r : ℝ), ?_⟩
      rintro v ⟨z', hz'_ker, hz'_l1, rfl⟩
      exact hmax z' hz'_ker hz'_l1
  exact ⟨hnorm_eq, hdotR, hmin, hmax, hinf, hsup⟩

/-- At a positive radius, the dual vector has l1 norm equal to one.
On each nonzero coordinate, the shifted residual is equal to the radius with the same sign. -/
theorem certificate_support_signs_of_pos [Fintype i] [Fintype j]
    (A : Matrix i j ℚ) (c : j → ℚ) (y : i → ℚ) (z : j → ℚ) (r : ℚ)
    (hcert : checkCertificate A c y z r = true) (hr : 0 < r) :
    (∑ k : j, |z k| = 1) ∧
    (∀ k : j, z k ≠ 0 →
      |reweightQ A c y k| = r ∧
      (0 < z k → reweightQ A c y k = r) ∧
      (z k < 0 → reweightQ A c y k = -r) ∧
      EqualityOrbit.reweight (castMatrix A) (castVec c) (castVec y) k =
        Real.sign (castVec z k) * (r : ℝ) ∧
      Real.sign (EqualityOrbit.reweight (castMatrix A) (castVec c) (castVec y) k) =
        Real.sign (castVec z k)) := by
  obtain ⟨_, _, hker, hl1, _⟩ := (checkCertificate_eq_true_iff A c y z r).mp hcert
  obtain ⟨hnorm_eq, hdotR, _, _, _, _⟩ := certificate_exact_minimax A c y z r hcert
  have hkerR : castMatrix A *ᵥ castVec z = 0 := by
    rw [← castVec_mulVec, hker]
    funext a
    simp [castVec]
  have hl1R : ∑ k : j, |castVec z k| ≤ 1 := by
    rw [← cast_sum_abs]
    exact_mod_cast hl1
  have hposR : 0 < ‖EqualityOrbit.reweight (castMatrix A) (castVec c) (castVec y)‖ := by
    rw [hnorm_eq]
    exact_mod_cast hr
  obtain ⟨hl1_eqR, hextR⟩ :=
    OrbitCircuit.dual_extremality (castMatrix A) (castVec c) (castVec y) (castVec z)
      hkerR hl1R (by rw [hnorm_eq, hdotR]) hposR
  have hl1_eqQ : ∑ k : j, |z k| = 1 := by
    apply Rat.cast_injective (α := ℝ)
    simpa [cast_sum_abs] using hl1_eqR
  refine ⟨hl1_eqQ, fun k hzk => ?_⟩
  have hzkR : castVec z k ≠ 0 := by
    simpa [castVec] using hzk
  obtain ⟨habsR, hvalR, hsignR⟩ := hextR k hzkR
  rw [hnorm_eq] at habsR hvalR
  have habsQ : |reweightQ A c y k| = r := by
    apply Rat.cast_injective (α := ℝ)
    simpa [← castVec_reweightQ, castVec] using habsR
  have hposQ : 0 < z k → reweightQ A c y k = r := by
    intro hpos
    apply Rat.cast_injective (α := ℝ)
    have hpos' : (0 : ℝ) < castVec z k := by
      unfold castVec
      exact_mod_cast hpos
    have h := hvalR
    rw [Real.sign_of_pos hpos', one_mul, ← castVec_reweightQ] at h
    exact h
  have hnegQ : z k < 0 → reweightQ A c y k = -r := by
    intro hneg
    apply Rat.cast_injective (α := ℝ)
    have hneg' : castVec z k < (0 : ℝ) := by
      unfold castVec
      exact_mod_cast hneg
    have h := hvalR
    rw [Real.sign_of_neg hneg', neg_one_mul, ← castVec_reweightQ] at h
    simpa [castVec] using h
  exact ⟨habsQ, hposQ, hnegQ, hvalR, hsignR⟩

end Certificate

section RationalExistence

variable {i j : Type*}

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

private lemma ratLinearMap_mulVec [Fintype j]
    (φ : ℝ →ₗ[ℚ] ℚ) (A : Matrix i j ℚ) (x : j → ℝ) (a : i) :
    (A *ᵥ (fun b => φ (x b))) a = φ ((castMatrix A *ᵥ x) a) := by
  simp only [Matrix.mulVec, dotProduct, castMatrix, Matrix.map_apply, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h := φ.map_smul (A a b) (x b)
  rw [Rat.smul_def, smul_eq_mul] at h
  exact h.symm

private lemma mulVec_sum {α β R : Type*} [Fintype α] [Fintype β] [CommSemiring R]
    (M : Matrix α β R) {ι : Type*} (s : Finset ι) (f : ι → β → R) :
    M *ᵥ ∑ t ∈ s, f t = ∑ t ∈ s, M *ᵥ f t := by
  change Matrix.mulVecLin M (∑ t ∈ s, f t) = ∑ t ∈ s, Matrix.mulVecLin M (f t)
  exact map_sum (Matrix.mulVecLin M) f s

private lemma ker_ratCast_decomp [Fintype i] [Fintype j] [DecidableEq i]
    (B : Matrix j i ℚ) (d : i → ℝ) (hd : castMatrix B *ᵥ d = 0) :
    ∃ u : i → (i → ℚ),
      (∀ a : i, B *ᵥ u a = 0) ∧
      d = ∑ a : i, d a • castVec (u a) := by
  let K : Submodule ℚ (i → ℚ) := LinearMap.ker (Matrix.mulVecLin B)
  obtain ⟨C, hKC⟩ := Submodule.exists_isCompl K
  have hdecomp : ∀ a : i, ∃ u_a : i → ℚ, ∃ v_a : C,
      B *ᵥ u_a = 0 ∧ u_a + (v_a : i → ℚ) = Pi.single a (1 : ℚ) := by
    intro a
    have hmem : (Pi.single a (1 : ℚ) : i → ℚ) ∈ K ⊔ C := by
      rw [hKC.sup_eq_top]
      trivial
    rcases Submodule.mem_sup.mp hmem with ⟨u_a, hu_a, v_a, hv_a, huv_a⟩
    exact ⟨u_a, ⟨v_a, hv_a⟩, LinearMap.mem_ker.mp hu_a, huv_a⟩
  choose u v hu_ker huv using hdecomp
  have hd_split : d = (∑ a : i, d a • castVec (u a)) + ∑ a : i, d a • castVec (v a : i → ℚ) := by
    rw [← Finset.sum_add_distrib]
    funext b
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have hterm : ∀ a : i, d a * castVec (u a) b + d a * castVec (v a : i → ℚ) b =
        d a * (((Pi.single a (1 : ℚ) : i → ℚ) b : ℚ) : ℝ) := by
      intro a
      rw [← mul_add]
      congr 1
      have h := congrFun (huv a) b
      simpa [castVec] using congrArg ((↑) : ℚ → ℝ) h
    simp_rw [hterm]
    simp [Pi.single_apply, apply_ite]
  let bC := Module.finBasis ℚ C
  let α : Fin (Module.finrank ℚ C) → ℝ :=
    fun t => ∑ a : i, d a * ((bC.repr (v a) t : ℚ) : ℝ)
  have hw_eq : ∑ a : i, d a • castVec (v a : i → ℚ) =
      ∑ t : Fin (Module.finrank ℚ C), α t • castVec (bC t : i → ℚ) := by
    have hv_repr : ∀ a : i, castVec (v a : i → ℚ) =
        ∑ t : Fin (Module.finrank ℚ C),
          ((bC.repr (v a) t : ℚ) : ℝ) • castVec (bC t : i → ℚ) := by
      intro a
      have hrepr : (v a : i → ℚ) = ∑ t : Fin (Module.finrank ℚ C),
          bC.repr (v a) t • (bC t : i → ℚ) := by
        simpa using congrArg Subtype.val (bC.sum_repr (v a)).symm
      funext b
      rw [castVec, hrepr]
      simp [castVec]
    simp_rw [hv_repr, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_smul]
  have hw_ker : castMatrix B *ᵥ (∑ t : Fin (Module.finrank ℚ C), α t • castVec (bC t : i → ℚ)) = 0 := by
    have hu_kerR : castMatrix B *ᵥ (∑ a : i, d a • castVec (u a)) = 0 := by
      rw [mulVec_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [Matrix.mulVec_smul, ← castVec_mulVec, hu_ker a]
      ext k
      simp [castVec]
    rw [← hw_eq]
    have h0 : castMatrix B *ᵥ ((∑ a : i, d a • castVec (u a)) +
        ∑ a : i, d a • castVec (v a : i → ℚ)) = 0 := by
      rw [← hd_split]
      exact hd
    rw [Matrix.mulVec_add, hu_kerR, zero_add] at h0
    exact h0
  have hα_zero : ∀ t : Fin (Module.finrank ℚ C), α t = 0 := by
    intro t₀
    refine Classical.byContradiction fun hne => ?_
    obtain ⟨φ, hφ⟩ := exists_ratLinearMap_apply_eq_one hne
    let wQ : C := ∑ t : Fin (Module.finrank ℚ C), φ (α t) • bC t
    have hwQ_ker : B *ᵥ (wQ : i → ℚ) = 0 := by
      funext k
      have hcoord : (∑ t : Fin (Module.finrank ℚ C), α t • castVec (bC t : i → ℚ)) =
          fun a => ∑ t : Fin (Module.finrank ℚ C), α t * ((bC t : i → ℚ) a : ℝ) := by
        funext a
        simp [castVec]
      have hwQ_val : (wQ : i → ℚ) = fun a =>
          φ ((∑ t : Fin (Module.finrank ℚ C), α t • castVec (bC t : i → ℚ)) a) := by
        funext a
        rw [hcoord]
        simp only [wQ, AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, map_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        have h := φ.map_smul ((bC t : i → ℚ) a) (α t)
        rw [Rat.smul_def, smul_eq_mul] at h
        rw [mul_comm, ← h, mul_comm]
      rw [hwQ_val, ratLinearMap_mulVec, hw_ker]
      simp
    have hwQ_memK : (wQ : i → ℚ) ∈ K := LinearMap.mem_ker.mpr hwQ_ker
    have hwQ_bot : (wQ : i → ℚ) ∈ K ⊓ C := ⟨hwQ_memK, wQ.property⟩
    rw [hKC.inf_eq_bot, Submodule.mem_bot] at hwQ_bot
    have hwQ_eq0 : wQ = 0 := Subtype.ext hwQ_bot
    have hcoeff0 : φ (α t₀) = 0 := by
      have hrepr := bC.repr.map_eq_zero_iff.mpr hwQ_eq0
      have hlin : bC.repr wQ t₀ = φ (α t₀) := by
        simp [wQ, Finsupp.single_apply]
      rw [← hlin, hrepr, Finsupp.zero_apply]
    exact one_ne_zero (hφ.symm.trans hcoeff0)
  have hw_zero : ∑ a : i, d a • castVec (v a : i → ℚ) = 0 := by
    rw [hw_eq]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [hα_zero t, zero_smul]
  refine ⟨u, hu_ker, ?_⟩
  conv_lhs => rw [hd_split]
  rw [hw_zero, add_zero]

/-- Each rational matrix and cost vector has a rational witness that the certificate accepts.
Its dual support has a maximum of `Fintype.card i + 1` entries. -/
theorem exists_rational_certificate [Fintype i] [Fintype j]
    (A : Matrix i j ℚ) (c : j → ℚ) :
    ∃ (y : i → ℚ) (z : j → ℚ) (r : ℚ),
      checkCertificate A c y z r = true ∧
      Set.ncard {k : j | z k ≠ 0} ≤ Fintype.card i + 1 := by
  classical
  let AR : Matrix i j ℝ := castMatrix A
  let cR : j → ℝ := castVec c
  obtain ⟨φ₁, hφ₁⟩ := exists_ratLinearMap_apply_eq_one (one_ne_zero : (1 : ℝ) ≠ 0)
  obtain ⟨yR, z₀, hz₀_ker, hz₀_l1, heq₀⟩ := OrbitMinimax.exists_minimax_witnesses AR cR
  rcases eq_or_lt_of_le (norm_nonneg (EqualityOrbit.reweight AR cR yR)) with hzero | hpos
  · have hzero' : ‖EqualityOrbit.reweight AR cR yR‖ = 0 := hzero.symm
    have hrew0 : EqualityOrbit.reweight AR cR yR = 0 := norm_eq_zero.mp hzero'
    let yQ : i → ℚ := fun a => φ₁ (yR a)
    have hyQ_rew : ∀ k : j, reweightQ A c yQ k = 0 := by
      intro k
      have hkR : (ARᵀ *ᵥ yR) k = ((-c k : ℚ) : ℝ) := by
        have h := congrFun hrew0 k
        simp only [EqualityOrbit.reweight, Pi.add_apply, Pi.zero_apply, cR, castVec] at h
        push_cast
        linarith
      have hcastT : castMatrix Aᵀ = ARᵀ := by
        ext b a
        rfl
      have hAT : (Aᵀ *ᵥ yQ) k = -c k := by
        have h1 := ratLinearMap_mulVec φ₁ Aᵀ yR k
        rw [hcastT, hkR, ratLinearMap_ratCast φ₁ hφ₁ (-c k)] at h1
        exact h1
      simp [reweightQ, hAT]
    refine ⟨yQ, 0, 0, ?_, ?_⟩
    · rw [checkCertificate_eq_true_iff]
      refine ⟨le_rfl, fun k => by simp [hyQ_rew k], Matrix.mulVec_zero A, by simp, by simp⟩
    · simp
  · obtain ⟨zR, hzR_ker, hzR_l1, hzR_eq, hzR_card, _, hzR_slice, _⟩ :=
      OrbitCircuit.exists_circuit_witness_of_pos AR cR yR z₀ hz₀_ker hz₀_l1 heq₀ hpos
    have hzR_ne : ∃ k₀ : j, zR k₀ ≠ 0 := by
      by_contra hall
      push_neg at hall
      have hsum0 : ∑ k : j, |zR k| = 0 := Finset.sum_eq_zero fun k _ => by simp [hall k]
      linarith [hzR_l1, hsum0]
    obtain ⟨k₀, hk₀⟩ := hzR_ne
    let uR : j → ℝ := (zR k₀)⁻¹ • zR
    let uQ : j → ℚ := fun k => φ₁ (uR k)
    have huQ_ker : A *ᵥ uQ = 0 := by
      funext a
      rw [ratLinearMap_mulVec φ₁ A uR a]
      have huR_ker : AR *ᵥ uR = 0 := by
        simp [uR, Matrix.mulVec_smul, hzR_ker]
      change φ₁ ((AR *ᵥ uR) a) = 0
      simp [huR_ker]
    have huQ_supp : Function.support (castVec uQ) ⊆ Function.support zR := by
      intro k hk hzk0
      have huRk0 : uR k = 0 := by simp [uR, hzk0]
      have huQk0 : uQ k = 0 := by simp [uQ, huRk0]
      exact hk (by simp [castVec, huQk0])
    have huQ_kerR : AR *ᵥ castVec uQ = 0 := by
      rw [← castVec_mulVec, huQ_ker]
      funext a
      simp [castVec]
    obtain ⟨t, ht⟩ := hzR_slice (castVec uQ) huQ_kerR huQ_supp
    have huQ_k0 : uQ k₀ = 1 := by
      have huRk0 : uR k₀ = 1 := inv_mul_cancel₀ hk₀
      simp [uQ, huRk0, hφ₁]
    have ht_eq : t * zR k₀ = 1 := by
      have h := congrFun ht k₀
      simpa [castVec, huQ_k0] using h.symm
    have ht_ne : t ≠ 0 := left_ne_zero_of_mul_eq_one ht_eq
    have hzR_from_uQ : zR = zR k₀ • castVec uQ := by
      rw [ht, smul_smul, mul_comm (zR k₀) t, ht_eq, one_smul]
    have hnorm_uQ : |zR k₀| * ((∑ k : j, |uQ k| : ℚ) : ℝ) = 1 := by
      rw [cast_sum_abs]
      have hsum : ∑ k : j, |zR k| = |zR k₀| * ∑ k : j, |castVec uQ k| := by
        conv_lhs => rw [hzR_from_uQ]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [abs_mul]
      linarith [hzR_l1, hsum]
    have hsum_uQ_pos : (0 : ℚ) < ∑ k : j, |uQ k| := by
      have hge : |uQ k₀| ≤ ∑ k : j, |uQ k| :=
        Finset.single_le_sum (fun k _ => abs_nonneg (uQ k)) (Finset.mem_univ k₀)
      rw [huQ_k0, abs_one] at hge
      linarith
    let scaleQ : ℚ := if 0 < zR k₀ then (∑ k : j, |uQ k|)⁻¹ else -(∑ k : j, |uQ k|)⁻¹
    have hscale_cast : (scaleQ : ℝ) = zR k₀ := by
      have hinv : ((∑ k : j, |uQ k| : ℚ) : ℝ)⁻¹ = |zR k₀| := by
        have hposS : ((∑ k : j, |uQ k| : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hsum_uQ_pos.ne'
        apply mul_right_cancel₀ hposS
        rw [inv_mul_cancel₀ hposS]
        exact hnorm_uQ.symm
      by_cases hlt : 0 < zR k₀
      · simp only [scaleQ, if_pos hlt, Rat.cast_inv]
        rw [hinv, abs_of_pos hlt]
      · have hneg : zR k₀ < 0 := lt_of_le_of_ne (not_lt.mp hlt) hk₀
        simp only [scaleQ, if_neg hlt, Rat.cast_neg, Rat.cast_inv]
        rw [hinv, abs_of_neg hneg, neg_neg]
    let zQ : j → ℚ := scaleQ • uQ
    have hzQ_cast : castVec zQ = zR := by
      funext k
      rw [hzR_from_uQ]
      simp [zQ, castVec, hscale_cast]
    have hzQ_ker : A *ᵥ zQ = 0 := by
      simp [zQ, Matrix.mulVec_smul, huQ_ker]
    have hzQ_l1 : ∑ k : j, |zQ k| ≤ 1 := by
      have h : ((∑ k : j, |zQ k| : ℚ) : ℝ) ≤ (1 : ℚ) := by
        rw [cast_sum_abs, hzQ_cast, hzR_l1]
        norm_num
      exact_mod_cast h
    let rQ : ℚ := c ⬝ᵥ zQ
    have hrQ_cast : (rQ : ℝ) = ‖EqualityOrbit.reweight AR cR yR‖ := by
      rw [hzR_eq, ← hzQ_cast, ← cast_dotProduct]
    have hrQ_pos : 0 < rQ := by
      have h : (0 : ℝ) < (rQ : ℝ) := by rw [hrQ_cast]; exact hpos
      exact_mod_cast h
    have hyR_le : ∀ k : j, |EqualityOrbit.reweight AR cR yR k| ≤ (rQ : ℝ) := by
      intro k
      rw [hrQ_cast, ← Real.norm_eq_abs]
      exact norm_le_pi_norm (EqualityOrbit.reweight AR cR yR) k
    let Spos : Finset j := Finset.univ.filter fun k => EqualityOrbit.reweight AR cR yR k = (rQ : ℝ)
    let Sneg : Finset j := Finset.univ.filter fun k => EqualityOrbit.reweight AR cR yR k = -(rQ : ℝ)
    let S : Finset j := Spos ∪ Sneg
    let pQ : i → ℚ := fun a => φ₁ (yR a)
    have hcastT : castMatrix Aᵀ = ARᵀ := by
      ext b a
      rfl
    have hpQ_pos : ∀ k ∈ Spos, reweightQ A c pQ k = rQ := by
      intro k hk
      have hkR : EqualityOrbit.reweight AR cR yR k = (rQ : ℝ) := (Finset.mem_filter.mp hk).2
      have hAT_R : (ARᵀ *ᵥ yR) k = ((rQ - c k : ℚ) : ℝ) := by
        simp only [EqualityOrbit.reweight, Pi.add_apply, cR, castVec] at hkR
        push_cast
        linarith
      have hAT_Q : (Aᵀ *ᵥ pQ) k = rQ - c k := by
        have h1 := ratLinearMap_mulVec φ₁ Aᵀ yR k
        rw [hcastT, hAT_R, ratLinearMap_ratCast φ₁ hφ₁ (rQ - c k)] at h1
        exact h1
      simp [reweightQ, hAT_Q]
    have hpQ_neg : ∀ k ∈ Sneg, reweightQ A c pQ k = -rQ := by
      intro k hk
      have hkR : EqualityOrbit.reweight AR cR yR k = -(rQ : ℝ) := (Finset.mem_filter.mp hk).2
      have hAT_R : (ARᵀ *ᵥ yR) k = ((-rQ - c k : ℚ) : ℝ) := by
        simp only [EqualityOrbit.reweight, Pi.add_apply, cR, castVec] at hkR
        push_cast
        linarith
      have hAT_Q : (Aᵀ *ᵥ pQ) k = -rQ - c k := by
        have h1 := ratLinearMap_mulVec φ₁ Aᵀ yR k
        rw [hcastT, hAT_R, ratLinearMap_ratCast φ₁ hφ₁ (-rQ - c k)] at h1
        exact h1
      simp [reweightQ, hAT_Q]
    let B : Matrix {k : j // k ∈ S} i ℚ := Matrix.submatrix Aᵀ Subtype.val id
    let dR : i → ℝ := yR - castVec pQ
    have hdR_ker : castMatrix B *ᵥ dR = 0 := by
      funext x
      rcases x with ⟨k, hk⟩
      have hAT_diff : (castMatrix B *ᵥ dR) ⟨k, hk⟩ =
          EqualityOrbit.reweight AR cR yR k -
            EqualityOrbit.reweight AR cR (castVec pQ) k := by
        have hB : (castMatrix B *ᵥ dR) ⟨k, hk⟩ = (ARᵀ *ᵥ dR) k := rfl
        rw [hB]
        simp only [dR, EqualityOrbit.reweight, Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply]
        ring
      have hrewP : EqualityOrbit.reweight AR cR (castVec pQ) = castVec (reweightQ A c pQ) :=
        (castVec_reweightQ A c pQ).symm
      rw [hAT_diff, hrewP]
      rcases Finset.mem_union.mp hk with hkpos | hkneg
      · have h1 := (Finset.mem_filter.mp hkpos).2
        have h2 := hpQ_pos k hkpos
        simp [h1, h2, castVec]
      · have h1 := (Finset.mem_filter.mp hkneg).2
        have h2 := hpQ_neg k hkneg
        simp [h1, h2, castVec]
    obtain ⟨u, hu_ker, hdR_decomp⟩ := ker_ratCast_decomp B dR hdR_ker
    have hu_S : ∀ a : i, ∀ k ∈ S, (Aᵀ *ᵥ u a) k = 0 := fun a k hk =>
      congrFun (hu_ker a) ⟨k, hk⟩
    let gap : j → ℝ := fun k =>
      min (if k ∈ Spos then 1 else (rQ : ℝ) - EqualityOrbit.reweight AR cR yR k)
          (if k ∈ Sneg then 1 else EqualityOrbit.reweight AR cR yR k - (-(rQ : ℝ)))
    have hgap_pos : ∀ k : j, 0 < gap k := by
      intro k
      refine lt_min ?_ ?_
      · split_ifs with hk
        · norm_num
        · have hle : EqualityOrbit.reweight AR cR yR k ≤ (rQ : ℝ) := (abs_le.mp (hyR_le k)).2
          have hne : EqualityOrbit.reweight AR cR yR k ≠ (rQ : ℝ) := by
            simpa [Spos] using hk
          linarith [lt_of_le_of_ne hle hne]
      · split_ifs with hk
        · norm_num
        · have hle : -(rQ : ℝ) ≤ EqualityOrbit.reweight AR cR yR k := (abs_le.mp (hyR_le k)).1
          have hne : EqualityOrbit.reweight AR cR yR k ≠ -(rQ : ℝ) := by
            simpa [Sneg] using hk
          linarith [lt_of_le_of_ne hle hne.symm]
    let δ : ℝ := (insert (1 : ℝ) (Finset.univ.image gap)).min' (Finset.insert_nonempty _ _)
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_min'_iff]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · norm_num
      · rcases Finset.mem_image.mp hx' with ⟨k, _, rfl⟩
        exact hgap_pos k
    have hδ_le : ∀ k : j, δ ≤ gap k := fun k =>
      Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem gap (Finset.mem_univ k)))
    let M : ℝ := 1 + ∑ k : j, ∑ a : i, |(ARᵀ *ᵥ castVec (u a)) k|
    have hM_pos : 0 < M := by
      dsimp only [M]
      have hnn : 0 ≤ ∑ k : j, ∑ a : i, |(ARᵀ *ᵥ castVec (u a)) k| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have happrox : ∀ a : i, ∃ q : ℚ, |(q : ℝ) - dR a| < δ / M := by
      intro a
      have hlt : dR a - δ / M < dR a + δ / M := by
        have hpos' : 0 < δ / M := div_pos hδ_pos hM_pos
        linarith
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    choose q hq using happrox
    let yQ : i → ℚ := pQ + ∑ a : i, q a • u a
    have hyQ_rew : ∀ k : j, |reweightQ A c yQ k| ≤ rQ := by
      intro k
      have hyQ_eq : reweightQ A c yQ k =
          reweightQ A c pQ k + ∑ a : i, q a * (Aᵀ *ᵥ u a) k := by
        simp [yQ, reweightQ, Matrix.mulVec_add, mulVec_sum, Matrix.mulVec_smul,
          add_assoc]
      by_cases hkS : k ∈ S
      · have hsum0 : ∑ a : i, q a * (Aᵀ *ᵥ u a) k = 0 :=
          Finset.sum_eq_zero fun a _ => by rw [hu_S a k hkS, mul_zero]
        rw [hyQ_eq, hsum0, add_zero]
        rcases Finset.mem_union.mp hkS with hkpos | hkneg
        · rw [hpQ_pos k hkpos, abs_of_pos hrQ_pos]
        · rw [hpQ_neg k hkneg, abs_neg, abs_of_pos hrQ_pos]
      · have hkpos : k ∉ Spos := fun h => hkS (Finset.mem_union_left Sneg h)
        have hkneg : k ∉ Sneg := fun h => hkS (Finset.mem_union_right Spos h)
        have hdiff_lt :
            |EqualityOrbit.reweight AR cR (castVec yQ) k -
              EqualityOrbit.reweight AR cR yR k| < δ := by
          have hyQ_R : castVec yQ - yR = ∑ a : i, ((q a : ℝ) - dR a) • castVec (u a) := by
            have hyR_eq : yR = castVec pQ + ∑ a : i, dR a • castVec (u a) := by
              rw [← hdR_decomp]
              simp [dR]
            have hyQ_cast : castVec yQ = castVec pQ + ∑ a : i, (q a : ℝ) • castVec (u a) := by
              funext b
              simp [yQ, castVec]
            rw [hyQ_cast, hyR_eq, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [sub_smul]
          have hrew_diff :
              EqualityOrbit.reweight AR cR (castVec yQ) k -
                EqualityOrbit.reweight AR cR yR k =
                ∑ a : i, ((q a : ℝ) - dR a) * (ARᵀ *ᵥ castVec (u a)) k := by
            have h1 : EqualityOrbit.reweight AR cR (castVec yQ) -
                EqualityOrbit.reweight AR cR yR = ARᵀ *ᵥ (castVec yQ - yR) := by
              simp [EqualityOrbit.reweight, Matrix.mulVec_sub]
            have h2 := congrFun h1 k
            rw [hyQ_R, mulVec_sum] at h2
            simpa [Matrix.mulVec_smul] using h2
          rw [hrew_diff]
          have hbound1 :
              |∑ a : i, ((q a : ℝ) - dR a) * (ARᵀ *ᵥ castVec (u a)) k| ≤
                ∑ a : i, |(q a : ℝ) - dR a| * |(ARᵀ *ᵥ castVec (u a)) k| := by
            calc
              |∑ a : i, ((q a : ℝ) - dR a) * (ARᵀ *ᵥ castVec (u a)) k|
                  ≤ ∑ a : i, |((q a : ℝ) - dR a) * (ARᵀ *ᵥ castVec (u a)) k| :=
                      Finset.abs_sum_le_sum_abs _ _
              _ = ∑ a : i, |(q a : ℝ) - dR a| * |(ARᵀ *ᵥ castVec (u a)) k| := by
                      refine Finset.sum_congr rfl fun a _ => abs_mul _ _
          have hbound2 :
              ∑ a : i, |(q a : ℝ) - dR a| * |(ARᵀ *ᵥ castVec (u a)) k| ≤
                (δ / M) * ∑ a : i, |(ARᵀ *ᵥ castVec (u a)) k| := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun a _ => ?_
            exact mul_le_mul_of_nonneg_right (le_of_lt (hq a)) (abs_nonneg _)
          have hsum_le_M : ∑ a : i, |(ARᵀ *ᵥ castVec (u a)) k| < M := by
            dsimp only [M]
            have hle_all :
                ∑ a : i, |(ARᵀ *ᵥ castVec (u a)) k| ≤
                  ∑ k' : j, ∑ a : i, |(ARᵀ *ᵥ castVec (u a)) k'| :=
              Finset.single_le_sum
                (f := fun k' => ∑ a : i, |(ARᵀ *ᵥ castVec (u a)) k'|)
                (fun k' _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k)
            linarith [hle_all]
          have hbound3 : (δ / M) * ∑ a : i, |(ARᵀ *ᵥ castVec (u a)) k| < δ := by
            have h1 : (δ / M) * ∑ a : i, |(ARᵀ *ᵥ castVec (u a)) k| < (δ / M) * M :=
              mul_lt_mul_of_pos_left hsum_le_M (div_pos hδ_pos hM_pos)
            rwa [div_mul_cancel₀ _ hM_pos.ne'] at h1
          exact lt_of_le_of_lt (hbound1.trans hbound2) hbound3
        have hgap_pos_le : δ ≤ (rQ : ℝ) - EqualityOrbit.reweight AR cR yR k := by
          have h := (hδ_le k).trans (min_le_left _ _)
          simpa [if_neg hkpos] using h
        have hgap_neg_le : δ ≤ EqualityOrbit.reweight AR cR yR k - (-(rQ : ℝ)) := by
          have h := (hδ_le k).trans (min_le_right _ _)
          simpa [if_neg hkneg] using h
        have hcast_le : |EqualityOrbit.reweight AR cR (castVec yQ) k| ≤ (rQ : ℝ) := by
          rw [abs_le]
          have hdiff := abs_lt.mp hdiff_lt
          constructor <;> linarith
        have hcast_le' : (|reweightQ A c yQ k| : ℝ) ≤ (rQ : ℝ) := by
          have hrewY : EqualityOrbit.reweight AR cR (castVec yQ) = castVec (reweightQ A c yQ) :=
            (castVec_reweightQ A c yQ).symm
          rw [hrewY] at hcast_le
          simpa [castVec] using hcast_le
        exact_mod_cast hcast_le'
    have hzQ_card : Set.ncard {k : j | zQ k ≠ 0} ≤ Fintype.card i + 1 := by
      have hset : {k : j | zQ k ≠ 0} = {k : j | zR k ≠ 0} := by
        ext k
        rw [← hzQ_cast]
        simp [castVec]
      rw [hset]
      exact hzR_card
    refine ⟨yQ, zQ, rQ, ?_, hzQ_card⟩
    rw [checkCertificate_eq_true_iff]
    exact ⟨le_of_lt hrQ_pos, hyQ_rew, hzQ_ker, hzQ_l1, rfl⟩

end RationalExistence

section ConcreteExample

/-- Rational constraint matrix of rank two. -/
def exampleA : Matrix (Fin 2) (Fin 3) ℚ :=
  !![1, 1, 0; 0, 1, 2]

/-- Rational cost vector for the example. -/
def exampleC : Fin 3 → ℚ :=
  ![1, 0, 1]

/-- Rational potential witness for the example. -/
def exampleY : Fin 2 → ℚ :=
  ![-2 / 5, -1 / 5]

/-- Sparse dual witness for the example. -/
def exampleZ : Fin 3 → ℚ :=
  ![2 / 5, -2 / 5, 1 / 5]

/-- Exact minimax radius for the example. -/
def exampleR : ℚ :=
  3 / 5

/-- Invalid radius witness that the certificate rejects. -/
def exampleInvalidR : ℚ :=
  2 / 5

#guard checkCertificate exampleA exampleC exampleY exampleZ exampleR = true
#guard checkCertificate exampleA exampleC exampleY exampleZ exampleInvalidR = false
#guard checkCertificate exampleA exampleC ![0, 0] exampleZ exampleR = false

/-- The constraint matrix of the example has rank two. -/
theorem example_rank_eq_two :
    Module.finrank ℚ (LinearMap.range (Matrix.mulVecLin exampleA)) = 2 := by
  have htop : LinearMap.range (Matrix.mulVecLin exampleA) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    refine ⟨![w 0, 0, w 1 / 2], ?_⟩
    ext k
    fin_cases k
    · simp [exampleA, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · simp [exampleA, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
  rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin]

/-- The witness shows that `3 / 5` is the exact real minimax optimum for the example. -/
theorem example_exact_optimum :
    (⨅ y' : Fin 2 → ℝ,
      ‖EqualityOrbit.reweight (castMatrix exampleA) (castVec exampleC) y'‖) = (3 / 5 : ℝ) ∧
    sSup { v : ℝ | ∃ z' : Fin 3 → ℝ,
      castMatrix exampleA *ᵥ z' = 0 ∧ (∑ k : Fin 3, |z' k| ≤ 1) ∧
      v = castVec exampleC ⬝ᵥ z' } = (3 / 5 : ℝ) := by
  have hcert : checkCertificate exampleA exampleC exampleY exampleZ exampleR = true := by
    rw [checkCertificate_eq_true_iff]
    refine ⟨by norm_num [exampleR], ?_, ?_, ?_, ?_⟩
    · intro k
      fin_cases k <;>
        (simp only [reweightQ, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Fin.sum_univ_two];
          simp [exampleA, exampleC, exampleY, exampleR, abs_eq_max_neg];
          norm_num)
    · funext k
      fin_cases k <;>
        (simp [exampleA, exampleZ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num)
    · simp [exampleZ, Fin.sum_univ_three, abs_eq_max_neg]
      norm_num
    · simp [exampleC, exampleZ, exampleR, dotProduct, Fin.sum_univ_three]
      norm_num
  obtain ⟨_, _, _, _, hinf, hsup⟩ :=
    certificate_exact_minimax exampleA exampleC exampleY exampleZ exampleR hcert
  have hr : (exampleR : ℝ) = (3 / 5 : ℝ) := by
    norm_num [exampleR]
  rw [hr] at hinf hsup
  exact ⟨hinf, hsup⟩

end ConcreteExample

end RationalOrbit

#print axioms RationalOrbit.checkCertificate_eq_true_iff
#print axioms RationalOrbit.certificate_exact_minimax
#print axioms RationalOrbit.certificate_support_signs_of_pos
#print axioms RationalOrbit.exists_rational_certificate
#print axioms RationalOrbit.example_rank_eq_two
#print axioms RationalOrbit.example_exact_optimum
