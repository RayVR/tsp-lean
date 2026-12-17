import OrbitSparsity
import RationalCone

open scoped BigOperators Matrix

namespace CutDictionary

section CoordinatesAndMatrices

variable {V k : Type*}

/-- Oriented pair `(a, b)` of different vertices with `a ≠ b`. -/
abbrev OrientedPair (V : Type*) := { e : V × V // e.1 ≠ e.2 }

/-- Make an oriented pair from different vertices `a` and `b`. -/
def mkPair (a b : V) (h : a ≠ b) : OrientedPair V :=
  ⟨(a, b), h⟩

/-- An oriented pair has endpoints `u` and `v` in one of the two orders. -/
def HasEndpoints (e : OrientedPair V) (u v : V) : Prop :=
  (e.1.1 = u ∧ e.1.2 = v) ∨ (e.1.1 = v ∧ e.1.2 = u)

/-- Unsigned vertex incidence matrix `A` on oriented pairs of different vertices.
Entry `(v, (a, b))` is `1` if `v = a` or `v = b`, and `0` if not. -/
def incidenceMatrix (V : Type*) [DecidableEq V] : Matrix V (OrientedPair V) ℚ :=
  Matrix.of fun v e => if v = e.1.1 ∨ v = e.1.2 then 1 else 0

/-- Cut semimetric for a vertex subset `S`.
The value is `1` when `S` separates `a` from `b`, and `0` if not. -/
def cutSemimetric [DecidableEq V] (S : Finset V) (a b : V) : ℚ :=
  if (a ∈ S ∧ b ∉ S) ∨ (a ∉ S ∧ b ∈ S) then 1 else 0

/-- Cut matrix `D` with `0` or `1` entries for a cut family `C`. -/
def cutMatrix [DecidableEq V] (C : k → Finset V) : Matrix (OrientedPair V) k ℚ :=
  Matrix.of fun e j => cutSemimetric (C j) e.1.1 e.1.2

/-- Rational gauge sum of cut semimetrics with vertex potentials `p` and split weights `w`. -/
def gaugeCutSum [DecidableEq V] [Fintype k] (C : k → Finset V)
    (p : V → ℚ) (w : k → ℚ) (e : OrientedPair V) : ℚ :=
  (∑ j : k, w j * cutSemimetric (C j) e.1.1 e.1.2) + p e.1.1 + p e.1.2

/-- Real gauge sum of cut semimetrics with vertex potentials `p` and split weights `w`. -/
def realGaugeCutSum [DecidableEq V] [Fintype k] (C : k → Finset V)
    (p : V → ℝ) (w : k → ℝ) (e : OrientedPair V) : ℝ :=
  (∑ j : k, w j * (cutSemimetric (C j) e.1.1 e.1.2 : ℝ)) + p e.1.1 + p e.1.2

/-- Rational residual for vertex potentials `p` and split weights `w` against rational costs `q`. -/
def cutResidualQ [Fintype V] [DecidableEq V] [Fintype k]
    (C : k → Finset V) (q : OrientedPair V → ℚ) (p : V → ℚ) (w : k → ℚ) :
    OrientedPair V → ℚ :=
  RationalCone.residualQ (incidenceMatrix V) q (cutMatrix C) p w

theorem cutSemimetric_self [DecidableEq V] (S : Finset V) (a : V) :
    cutSemimetric S a a = 0 := by
  by_cases ha : a ∈ S <;> simp [cutSemimetric, ha]

theorem cutSemimetric_symm [DecidableEq V] (S : Finset V) (a b : V) :
    cutSemimetric S a b = cutSemimetric S b a := by
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [cutSemimetric, ha, hb]

theorem cutSemimetric_nonneg [DecidableEq V] (S : Finset V) (a b : V) :
    0 ≤ cutSemimetric S a b := by
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [cutSemimetric, ha, hb]

theorem cutSemimetric_triangle [DecidableEq V] (S : Finset V) (a b c : V) :
    cutSemimetric S a c ≤ cutSemimetric S a b + cutSemimetric S b c := by
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S <;>
    simp [cutSemimetric, ha, hb, hc]

theorem incidenceMatrix_transpose_mulVec [Fintype V] [DecidableEq V]
    (p : V → ℚ) (e : OrientedPair V) :
    ((incidenceMatrix V)ᵀ *ᵥ p) e = p e.1.1 + p e.1.2 := by
  have hne : e.1.1 ≠ e.1.2 := e.2
  have hsplit :
      ∀ v : V,
        (if v = e.1.1 ∨ v = e.1.2 then (1 : ℚ) else 0) * p v =
          (if v = e.1.1 then p v else 0) + (if v = e.1.2 then p v else 0) := by
    intro v
    by_cases h1 : v = e.1.1
    · simp [h1, hne]
    · by_cases h2 : v = e.1.2 <;> simp [h1, h2, hne.symm]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, incidenceMatrix, Matrix.of_apply]
  rw [Finset.sum_congr rfl fun v _ => hsplit v, Finset.sum_add_distrib]
  simp

theorem castMatrix_incidenceMatrix_transpose_mulVec [Fintype V] [DecidableEq V]
    (p : V → ℝ) (e : OrientedPair V) :
    ((RationalOrbit.castMatrix (incidenceMatrix V))ᵀ *ᵥ p) e = p e.1.1 + p e.1.2 := by
  have hne : e.1.1 ≠ e.1.2 := e.2
  have hsplit :
      ∀ v : V,
        ((if v = e.1.1 ∨ v = e.1.2 then (1 : ℚ) else 0 : ℚ) : ℝ) * p v =
          (if v = e.1.1 then p v else 0) + (if v = e.1.2 then p v else 0) := by
    intro v
    by_cases h1 : v = e.1.1
    · simp [h1, hne]
    · by_cases h2 : v = e.1.2 <;> simp [h1, h2, hne.symm]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, RationalOrbit.castMatrix,
    Matrix.map_apply, incidenceMatrix, Matrix.of_apply]
  rw [Finset.sum_congr rfl fun v _ => hsplit v, Finset.sum_add_distrib]
  simp

theorem cutMatrix_mulVec [DecidableEq V] [Fintype k]
    (C : k → Finset V) (w : k → ℚ) (e : OrientedPair V) :
    (cutMatrix C *ᵥ w) e = ∑ j : k, w j * cutSemimetric (C j) e.1.1 e.1.2 := by
  simp only [Matrix.mulVec, dotProduct, cutMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem castMatrix_cutMatrix_mulVec [DecidableEq V] [Fintype k]
    (C : k → Finset V) (w : k → ℝ) (e : OrientedPair V) :
    (RationalOrbit.castMatrix (cutMatrix C) *ᵥ w) e =
      ∑ j : k, w j * (cutSemimetric (C j) e.1.1 e.1.2 : ℝ) := by
  simp only [Matrix.mulVec, dotProduct, RationalOrbit.castMatrix, Matrix.map_apply,
    cutMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem cutResidualQ_apply [Fintype V] [DecidableEq V] [Fintype k]
    (C : k → Finset V) (q : OrientedPair V → ℚ) (p : V → ℚ) (w : k → ℚ) (e : OrientedPair V) :
    cutResidualQ C q p w e =
      q e + p e.1.1 + p e.1.2 - ∑ j : k, w j * cutSemimetric (C j) e.1.1 e.1.2 := by
  simp only [cutResidualQ, RationalCone.residualQ, RationalOrbit.reweightQ, Pi.sub_apply,
    Pi.add_apply, incidenceMatrix_transpose_mulVec, cutMatrix_mulVec]
  ring

theorem gaugeCutSum_eq_mulVec [Fintype V] [DecidableEq V] [Fintype k]
    (C : k → Finset V) (p : V → ℚ) (w : k → ℚ) :
    gaugeCutSum C p w = cutMatrix C *ᵥ w + (incidenceMatrix V)ᵀ *ᵥ p := by
  funext e
  simp only [gaugeCutSum, Pi.add_apply, cutMatrix_mulVec, incidenceMatrix_transpose_mulVec]
  ring

theorem realGaugeCutSum_eq_mulVec [Fintype V] [DecidableEq V] [Fintype k]
    (C : k → Finset V) (p : V → ℝ) (w : k → ℝ) :
    realGaugeCutSum C p w =
      RationalOrbit.castMatrix (cutMatrix C) *ᵥ w +
        (RationalOrbit.castMatrix (incidenceMatrix V))ᵀ *ᵥ p := by
  funext e
  simp only [realGaugeCutSum, Pi.add_apply, castMatrix_cutMatrix_mulVec,
    castMatrix_incidenceMatrix_transpose_mulVec]
  ring

private lemma real_residual_eq_sub_gauge [Fintype V] [DecidableEq V] [Fintype k]
    (C : k → Finset V) (q : OrientedPair V → ℚ) (p : V → ℝ) (w : k → ℝ) :
    EqualityOrbit.reweight (RationalOrbit.castMatrix (incidenceMatrix V))
        (RationalOrbit.castVec q) p -
      RationalOrbit.castMatrix (cutMatrix C) *ᵥ w =
    fun e : OrientedPair V => (q e : ℝ) - realGaugeCutSum C (-p) w e := by
  funext e
  simp only [EqualityOrbit.reweight, Pi.sub_apply, Pi.add_apply, Pi.neg_apply,
    RationalOrbit.castVec, castMatrix_incidenceMatrix_transpose_mulVec,
    castMatrix_cutMatrix_mulVec, realGaugeCutSum]
  ring

private lemma sInf_gauge_eq_sInf_cone [Fintype V] [DecidableEq V] [Fintype k]
    (C : k → Finset V) (q : OrientedPair V → ℚ) :
    sInf { v : ℝ | ∃ (p : V → ℝ) (w : k → ℝ),
      (∀ j : k, 0 ≤ w j) ∧
      v = ‖fun e : OrientedPair V => (q e : ℝ) - realGaugeCutSum C p w e‖ } =
    sInf { v : ℝ | ∃ (p : V → ℝ) (w : k → ℝ),
      (∀ j : k, 0 ≤ w j) ∧
      v = ‖EqualityOrbit.reweight (RationalOrbit.castMatrix (incidenceMatrix V))
          (RationalOrbit.castVec q) p -
        RationalOrbit.castMatrix (cutMatrix C) *ᵥ w‖ } := by
  congr 1
  ext v
  constructor
  · rintro ⟨p, w, hw, rfl⟩
    refine ⟨-p, w, hw, ?_⟩
    rw [real_residual_eq_sub_gauge, neg_neg]
  · rintro ⟨p, w, hw, rfl⟩
    refine ⟨-p, w, hw, ?_⟩
    rw [real_residual_eq_sub_gauge]

end CoordinatesAndMatrices

section ExecutableCertificate

variable {V k : Type*}

/-- Executable Boolean certificate for joint optimization of vertex potentials `p`
and nonnegative split weights `w` against rational costs `q`. -/
def checkCutCertificate [Fintype V] [DecidableEq V] [Fintype k]
    (C : k → Finset V) (q : OrientedPair V → ℚ)
    (p : V → ℚ) (w : k → ℚ) (z : OrientedPair V → ℚ) (r : ℚ) : Bool :=
  RationalCone.checkCertificate (incidenceMatrix V) q (cutMatrix C) p w z r

/-- The Boolean certificate accepts `(p, w, z, r)` if and only if all seven geometric conditions hold. -/
theorem checkCutCertificate_eq_true_iff [Fintype V] [DecidableEq V] [Fintype k]
    (C : k → Finset V) (q : OrientedPair V → ℚ)
    (p : V → ℚ) (w : k → ℚ) (z : OrientedPair V → ℚ) (r : ℚ) :
    checkCutCertificate C q p w z r = true ↔
      0 ≤ r ∧
      (∀ j : k, 0 ≤ w j) ∧
      (∀ e : OrientedPair V,
        |q e + p e.1.1 + p e.1.2 - ∑ j : k, w j * cutSemimetric (C j) e.1.1 e.1.2| ≤ r) ∧
      incidenceMatrix V *ᵥ z = 0 ∧
      (∀ j : k, ((cutMatrix C)ᵀ *ᵥ z) j ≤ 0) ∧
      (∑ e : OrientedPair V, |z e| ≤ 1) ∧
      q ⬝ᵥ z = r := by
  unfold checkCutCertificate
  rw [RationalCone.checkCertificate_eq_true_iff]
  have hres :
      (∀ e : OrientedPair V, |RationalCone.residualQ (incidenceMatrix V) q (cutMatrix C) p w e| ≤ r) ↔
        ∀ e : OrientedPair V,
          |q e + p e.1.1 + p e.1.2 - ∑ j : k, w j * cutSemimetric (C j) e.1.1 e.1.2| ≤ r := by
    refine forall_congr' fun e => ?_
    change |cutResidualQ C q p w e| ≤ r ↔ _
    rw [cutResidualQ_apply]
  rw [hres]

/-- An accepted rational witness shows exact minimax attainment in sup norm for vertex potentials and nonnegative cut weights.
Each positive weight gives a zero dual cut entry. -/
theorem cut_certificate_exact_minimax [Fintype V] [DecidableEq V] [Fintype k]
    (C : k → Finset V) (q : OrientedPair V → ℚ)
    (p : V → ℚ) (w : k → ℚ) (z : OrientedPair V → ℚ) (r : ℚ)
    (hcert : checkCutCertificate C q p w z r = true) :
    (∀ j : k, 0 ≤ RationalOrbit.castVec w j) ∧
    ‖fun e : OrientedPair V =>
      (q e : ℝ) - realGaugeCutSum C (-RationalOrbit.castVec p) (RationalOrbit.castVec w) e‖ =
      (r : ℝ) ∧
    RationalOrbit.castVec q ⬝ᵥ RationalOrbit.castVec z = (r : ℝ) ∧
    (∀ (p' : V → ℝ) (w' : k → ℝ), (∀ j : k, 0 ≤ w' j) →
      (r : ℝ) ≤ ‖fun e : OrientedPair V => (q e : ℝ) - realGaugeCutSum C p' w' e‖) ∧
    (∀ z' : OrientedPair V → ℝ,
      RationalOrbit.castMatrix (incidenceMatrix V) *ᵥ z' = 0 →
      (∀ j : k, ((RationalOrbit.castMatrix (cutMatrix C))ᵀ *ᵥ z') j ≤ 0) →
      (∑ e : OrientedPair V, |z' e| ≤ 1) →
      RationalOrbit.castVec q ⬝ᵥ z' ≤ (r : ℝ)) ∧
    sInf { v : ℝ | ∃ (p' : V → ℝ) (w' : k → ℝ),
      (∀ j : k, 0 ≤ w' j) ∧
      v = ‖fun e : OrientedPair V => (q e : ℝ) - realGaugeCutSum C p' w' e‖ } = (r : ℝ) ∧
    sSup { v : ℝ | ∃ z' : OrientedPair V → ℝ,
      RationalOrbit.castMatrix (incidenceMatrix V) *ᵥ z' = 0 ∧
      (∀ j : k, ((RationalOrbit.castMatrix (cutMatrix C))ᵀ *ᵥ z') j ≤ 0) ∧
      (∑ e : OrientedPair V, |z' e| ≤ 1) ∧
      v = RationalOrbit.castVec q ⬝ᵥ z' } = (r : ℝ) ∧
    (∀ j : k, 0 < w j → ((cutMatrix C)ᵀ *ᵥ z) j = 0) := by
  obtain ⟨hw, hnorm, hdot, hmin, hmax, hinf, hsup, hcomp⟩ :=
    RationalCone.certificate_exact_minimax (incidenceMatrix V) q (cutMatrix C) p w z r hcert
  rw [real_residual_eq_sub_gauge] at hnorm
  rw [← sInf_gauge_eq_sInf_cone] at hinf
  refine ⟨hw, hnorm, hdot, ?_, hmax, hinf, hsup, hcomp⟩
  intro p' w' hw'
  have h := hmin (-p') w' hw'
  rw [real_residual_eq_sub_gauge, neg_neg] at h
  exact h

end ExecutableCertificate

section AttainmentAndSparsity

variable {V k : Type*}

/-- Each finite cut dictionary and rational cost vector has an accepted rational certificate.
It gives exact real minimax attainment, complementary slackness, and dual sparse support bounds. -/
theorem cut_dictionary_sparse_minimax [Fintype V] [DecidableEq V] [Fintype k]
    (C : k → Finset V) (q : OrientedPair V → ℚ) :
    ∃ (p : V → ℚ) (w : k → ℚ) (z : OrientedPair V → ℚ) (r : ℚ),
      checkCutCertificate C q p w z r = true ∧
      (∀ j : k, 0 ≤ w j) ∧
      ‖fun e : OrientedPair V =>
        (q e : ℝ) - realGaugeCutSum C (-RationalOrbit.castVec p) (RationalOrbit.castVec w) e‖ =
        (r : ℝ) ∧
      RationalOrbit.castVec q ⬝ᵥ RationalOrbit.castVec z = (r : ℝ) ∧
      sInf { v : ℝ | ∃ (p' : V → ℝ) (w' : k → ℝ),
        (∀ j : k, 0 ≤ w' j) ∧
        v = ‖fun e : OrientedPair V => (q e : ℝ) - realGaugeCutSum C p' w' e‖ } = (r : ℝ) ∧
      sSup { v : ℝ | ∃ z' : OrientedPair V → ℝ,
        RationalOrbit.castMatrix (incidenceMatrix V) *ᵥ z' = 0 ∧
        (∀ j : k, ((RationalOrbit.castMatrix (cutMatrix C))ᵀ *ᵥ z') j ≤ 0) ∧
        (∑ e : OrientedPair V, |z' e| ≤ 1) ∧
        v = RationalOrbit.castVec q ⬝ᵥ z' } = (r : ℝ) ∧
      (∀ j : k, 0 < w j → ((cutMatrix C)ᵀ *ᵥ z) j = 0) ∧
      Set.ncard (Function.support z) ≤
        (OrbitSparsity.activeStackedMatrix (incidenceMatrix V) (cutMatrix C)
          {j : k | ((cutMatrix C)ᵀ *ᵥ z) j = 0}).rank + 1 ∧
      Set.ncard (Function.support z) ≤
        (OrbitSparsity.stackedMatrix (RationalOrbit.castMatrix (incidenceMatrix V))
          (RationalOrbit.castMatrix (cutMatrix C))).rank + 1 ∧
      Set.ncard (Function.support z) ≤
        (RationalOrbit.castMatrix (incidenceMatrix V)).rank +
          (RationalOrbit.castMatrix (cutMatrix C)).rank + 1 ∧
      Set.ncard (Function.support z) ≤
        (RationalOrbit.castMatrix (incidenceMatrix V)).rank + Fintype.card k + 1 ∧
      Set.ncard (Function.support z) ≤ Fintype.card V + Fintype.card k + 1 := by
  obtain ⟨p, w, z, r, hcert, hw, hnorm, hdot, hinf, hsup, hcomp,
      hact, hstack, hadd, hrk, hcard⟩ :=
    OrbitSparsity.rational_cone_sparse_minimax (incidenceMatrix V) q (cutMatrix C)
  rw [real_residual_eq_sub_gauge] at hnorm
  rw [← sInf_gauge_eq_sInf_cone] at hinf
  exact ⟨p, w, z, r, hcert, hw, hnorm, hdot, hinf, hsup, hcomp, hact, hstack, hadd, hrk, hcard⟩

end AttainmentAndSparsity

section ZeroDistanceAndGaugeSum

variable {V k : Type*}

/-- The zero certificate accepts if and only if nonnegative cut weights `w` and potentials `-p` represent `q`. -/
theorem checkCutCertificate_zero_iff [Fintype V] [DecidableEq V] [Fintype k]
    (C : k → Finset V) (q : OrientedPair V → ℚ) (p : V → ℚ) (w : k → ℚ) :
    checkCutCertificate C q p w 0 0 = true ↔
      (∀ j : k, 0 ≤ w j) ∧ ∀ e : OrientedPair V, q e = gaugeCutSum C (-p) w e := by
  unfold checkCutCertificate
  rw [RationalCone.checkCertificate_zero_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hres e
    have he : cutResidualQ C q p w e = 0 := congrFun hres e
    rw [cutResidualQ_apply] at he
    simp only [gaugeCutSum, Pi.neg_apply]
    linarith
  · intro hq
    funext e
    change cutResidualQ C q p w e = 0
    rw [cutResidualQ_apply, hq e]
    simp only [gaugeCutSum, Pi.neg_apply]
    ring

/-- The sup-norm distance to the cut dictionary is zero if and only if `q` is a rational gauge sum of cut semimetrics. -/
theorem zero_distance_iff_gauge_cut_sum [Fintype V] [DecidableEq V] [Fintype k]
    (C : k → Finset V) (q : OrientedPair V → ℚ) :
    sInf { v : ℝ | ∃ (p : V → ℝ) (w : k → ℝ),
      (∀ j : k, 0 ≤ w j) ∧
      v = ‖fun e : OrientedPair V => (q e : ℝ) - realGaugeCutSum C p w e‖ } = 0 ↔
      ∃ (p : V → ℚ) (w : k → ℚ),
        (∀ j : k, 0 ≤ w j) ∧ ∀ e : OrientedPair V, q e = gaugeCutSum C p w e := by
  rw [sInf_gauge_eq_sInf_cone, RationalCone.zero_distance_iff_rational_membership]
  constructor
  · rintro ⟨p, w, hw, hq⟩
    refine ⟨p, w, hw, fun e => ?_⟩
    rw [gaugeCutSum_eq_mulVec, hq]
  · rintro ⟨p, w, hw, hq⟩
    refine ⟨p, w, hw, ?_⟩
    rw [← gaugeCutSum_eq_mulVec]
    exact funext hq

/-- A rational table has a real cut representation with potentials if and only if it has a rational representation. -/
theorem rational_gauge_cut_sum_iff_real_gauge_cut_sum [Fintype V] [DecidableEq V] [Fintype k]
    (C : k → Finset V) (q : OrientedPair V → ℚ) :
    (∃ (p : V → ℚ) (w : k → ℚ),
      (∀ j : k, 0 ≤ w j) ∧ ∀ e : OrientedPair V, q e = gaugeCutSum C p w e) ↔
    (∃ (p : V → ℝ) (w : k → ℝ),
      (∀ j : k, 0 ≤ w j) ∧ ∀ e : OrientedPair V, (q e : ℝ) = realGaugeCutSum C p w e) := by
  have hmem := RationalCone.rational_membership_iff_real_membership (incidenceMatrix V) q (cutMatrix C)
  constructor
  · rintro ⟨p, w, hw, hq⟩
    have hq' : q = cutMatrix C *ᵥ w + (incidenceMatrix V)ᵀ *ᵥ p := by
      rw [← gaugeCutSum_eq_mulVec]
      exact funext hq
    obtain ⟨pR, wR, hwR, hqR⟩ := hmem.mp ⟨p, w, hw, hq'⟩
    refine ⟨pR, wR, hwR, fun e => ?_⟩
    rw [realGaugeCutSum_eq_mulVec]
    exact congrFun hqR e
  · rintro ⟨pR, wR, hwR, hqR⟩
    have hqR' :
        RationalOrbit.castVec q =
          RationalOrbit.castMatrix (cutMatrix C) *ᵥ wR +
            (RationalOrbit.castMatrix (incidenceMatrix V))ᵀ *ᵥ pR := by
      rw [← realGaugeCutSum_eq_mulVec]
      exact funext hqR
    obtain ⟨p, w, hw, hq⟩ := hmem.mpr ⟨pR, wR, hwR, hqR'⟩
    refine ⟨p, w, hw, fun e => ?_⟩
    rw [gaugeCutSum_eq_mulVec, hq]

/-- A cost vector `q` is a gauge sum of cut semimetrics if and only if each feasible rational dual vector gives `q ⬝ᵥ z ≤ 0`. -/
theorem gauge_cut_sum_iff_dual_nonpos [Fintype V] [DecidableEq V] [Fintype k]
    (C : k → Finset V) (q : OrientedPair V → ℚ) :
    (∃ (p : V → ℚ) (w : k → ℚ),
      (∀ j : k, 0 ≤ w j) ∧ ∀ e : OrientedPair V, q e = gaugeCutSum C p w e) ↔
      ∀ z : OrientedPair V → ℚ,
        incidenceMatrix V *ᵥ z = 0 →
        (∀ j : k, ((cutMatrix C)ᵀ *ᵥ z) j ≤ 0) →
        q ⬝ᵥ z ≤ 0 := by
  have h := RationalCone.rational_membership_iff_dual_nonpos (incidenceMatrix V) q (cutMatrix C)
  constructor
  · rintro ⟨p, w, hw, hq⟩
    refine h.mp ⟨p, w, hw, ?_⟩
    rw [← gaugeCutSum_eq_mulVec]
    exact funext hq
  · intro hdual
    obtain ⟨p, w, hw, hq⟩ := h.mpr hdual
    refine ⟨p, w, hw, fun e => ?_⟩
    rw [gaugeCutSum_eq_mulVec, hq]

end ZeroDistanceAndGaugeSum

section LaminarQuartetExchange

variable {V k : Type*}

/-- A cut family is laminar when each pair of cuts is disjoint or nested. -/
def IsLaminar (C : k → Finset V) : Prop :=
  ∀ j₁ j₂ : k, Disjoint (C j₁) (C j₂) ∨ C j₁ ⊆ C j₂ ∨ C j₂ ⊆ C j₁

/-- A cut `S` separates the quartet `a b | c d` when `{a, b}` and `{c, d}` are on opposite sides of `S`. -/
def SeparatesQuartet (S : Finset V) (a b c d : V) : Prop :=
  (a ∈ S ∧ b ∈ S ∧ c ∉ S ∧ d ∉ S) ∨ (a ∉ S ∧ b ∉ S ∧ c ∈ S ∧ d ∈ S)

instance instDecidableSeparatesQuartet [DecidableEq V] (S : Finset V) (a b c d : V) :
    Decidable (SeparatesQuartet S a b c d) := by
  unfold SeparatesQuartet
  infer_instance

theorem separatesQuartet_comm_right {S : Finset V} {a b c d : V}
    (h : SeparatesQuartet S a b c d) : SeparatesQuartet S a b d c := by
  rcases h with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩
  · exact Or.inl ⟨ha, hb, hd, hc⟩
  · exact Or.inr ⟨ha, hb, hd, hc⟩

/-- For compatible cuts, the quartet sum is two if the second cut also separates `a b | c d`. Otherwise it is zero. -/
theorem cutSemimetric_quartet_eq_of_noncrossing [DecidableEq V]
    {S S₀ : Finset V} {a b c d : V}
    (hsep : SeparatesQuartet S₀ a b c d)
    (hnc : Disjoint S S₀ ∨ S ⊆ S₀ ∨ S₀ ⊆ S) :
    cutSemimetric S a c + cutSemimetric S b d - cutSemimetric S a b - cutSemimetric S c d =
      if SeparatesQuartet S a b c d then 2 else 0 := by
  rcases hsep with ⟨ha₀, hb₀, hc₀, hd₀⟩ | ⟨ha₀, hb₀, hc₀, hd₀⟩
  · rcases hnc with hdisj | hsub | hsup
    · have ha : a ∉ S := Finset.disjoint_right.mp hdisj ha₀
      have hb : b ∉ S := Finset.disjoint_right.mp hdisj hb₀
      by_cases hc : c ∈ S <;> by_cases hd : d ∈ S <;>
        (simp [cutSemimetric, SeparatesQuartet, ha, hb, hc, hd]; try norm_num)
    · have hc : c ∉ S := fun h => hc₀ (hsub h)
      have hd : d ∉ S := fun h => hd₀ (hsub h)
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
        (simp [cutSemimetric, SeparatesQuartet, ha, hb, hc, hd]; try norm_num)
    · have ha : a ∈ S := hsup ha₀
      have hb : b ∈ S := hsup hb₀
      by_cases hc : c ∈ S <;> by_cases hd : d ∈ S <;>
        (simp [cutSemimetric, SeparatesQuartet, ha, hb, hc, hd]; try norm_num)
  · rcases hnc with hdisj | hsub | hsup
    · have hc : c ∉ S := Finset.disjoint_right.mp hdisj hc₀
      have hd : d ∉ S := Finset.disjoint_right.mp hdisj hd₀
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
        (simp [cutSemimetric, SeparatesQuartet, ha, hb, hc, hd]; try norm_num)
    · have ha : a ∉ S := fun h => ha₀ (hsub h)
      have hb : b ∉ S := fun h => hb₀ (hsub h)
      by_cases hc : c ∈ S <;> by_cases hd : d ∈ S <;>
        (simp [cutSemimetric, SeparatesQuartet, ha, hb, hc, hd]; try norm_num)
    · have hc : c ∈ S := hsup hc₀
      have hd : d ∈ S := hsup hd₀
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
        (simp [cutSemimetric, SeparatesQuartet, ha, hb, hc, hd]; try norm_num)

/-- In a laminar family with nonnegative weights, a cut `C j₀` that separates `a b | c d` gives a minimum quartet gap of `2 * w j₀`. -/
theorem laminar_cut_sum_quartet_ge [DecidableEq V] [Fintype k]
    (C : k → Finset V) (w : k → ℚ)
    (hw : ∀ j : k, 0 ≤ w j)
    (hlam : IsLaminar C)
    {a b c d : V} {j₀ : k} (hsep : SeparatesQuartet (C j₀) a b c d) :
    2 * w j₀ ≤
      (∑ j : k, w j * cutSemimetric (C j) a c) +
      (∑ j : k, w j * cutSemimetric (C j) b d) -
      (∑ j : k, w j * cutSemimetric (C j) a b) -
      (∑ j : k, w j * cutSemimetric (C j) c d) := by
  have hcomb :
      (∑ j : k, w j * cutSemimetric (C j) a c) +
      (∑ j : k, w j * cutSemimetric (C j) b d) -
      (∑ j : k, w j * cutSemimetric (C j) a b) -
      (∑ j : k, w j * cutSemimetric (C j) c d) =
      ∑ j : k, w j *
        (cutSemimetric (C j) a c + cutSemimetric (C j) b d -
          cutSemimetric (C j) a b - cutSemimetric (C j) c d) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hcomb]
  have hterm_nn :
      ∀ j : k,
        0 ≤ w j *
          (cutSemimetric (C j) a c + cutSemimetric (C j) b d -
            cutSemimetric (C j) a b - cutSemimetric (C j) c d) := by
    intro j
    rw [cutSemimetric_quartet_eq_of_noncrossing hsep (hlam j j₀)]
    by_cases hj : SeparatesQuartet (C j) a b c d
    · rw [if_pos hj]
      linarith [hw j]
    · rw [if_neg hj, mul_zero]
  have hj₀_term :
      w j₀ *
        (cutSemimetric (C j₀) a c + cutSemimetric (C j₀) b d -
          cutSemimetric (C j₀) a b - cutSemimetric (C j₀) c d) = 2 * w j₀ := by
    rw [cutSemimetric_quartet_eq_of_noncrossing hsep (hlam j₀ j₀), if_pos hsep]
    ring
  calc
    2 * w j₀ =
        w j₀ *
          (cutSemimetric (C j₀) a c + cutSemimetric (C j₀) b d -
            cutSemimetric (C j₀) a b - cutSemimetric (C j₀) c d) := hj₀_term.symm
    _ ≤ ∑ j : k, w j *
          (cutSemimetric (C j) a c + cutSemimetric (C j) b d -
            cutSemimetric (C j) a b - cutSemimetric (C j) c d) :=
        Finset.single_le_sum (fun j _ => hterm_nn j) (Finset.mem_univ j₀)

private lemma cost_eq_of_hasEndpoints [Fintype V] [DecidableEq V] [Fintype k]
    (C : k → Finset V) (q : OrientedPair V → ℚ) (p : V → ℚ) (w : k → ℚ)
    {e : OrientedPair V} {u v : V} (he : HasEndpoints e u v) :
    q e =
      (∑ j : k, w j * cutSemimetric (C j) u v) - p u - p v + cutResidualQ C q p w e := by
  have hres := cutResidualQ_apply C q p w e
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2] at hres
    linarith
  · rw [h1, h2] at hres
    have hsum :
        (∑ j : k, w j * cutSemimetric (C j) v u) = ∑ j : k, w j * cutSemimetric (C j) u v :=
      Finset.sum_congr rfl fun j _ => by rw [cutSemimetric_symm]
    rw [hsum] at hres
    linarith

/-- Rational quartet margin for all orientations of the four edges in a laminar family.
Vertex potentials cancel, and the certified residual changes the gap by a maximum of `4 * r`. -/
theorem laminar_quartet_margin_oriented [Fintype V] [DecidableEq V] [Fintype k]
    (C : k → Finset V) (q : OrientedPair V → ℚ)
    (p : V → ℚ) (w : k → ℚ) (z : OrientedPair V → ℚ) (r : ℚ)
    (hcert : checkCutCertificate C q p w z r = true)
    (hlam : IsLaminar C)
    {a b c d : V} {j₀ : k} (hsep : SeparatesQuartet (C j₀) a b c d)
    {e₁ e₂ f₁ f₂ : OrientedPair V}
    (he₁ : HasEndpoints e₁ a b) (he₂ : HasEndpoints e₂ c d)
    (hf₁ : HasEndpoints f₁ a c) (hf₂ : HasEndpoints f₂ b d) :
    2 * w j₀ - 4 * r ≤ q f₁ + q f₂ - q e₁ - q e₂ := by
  obtain ⟨_, hw, hres_raw, _, _, _, _⟩ :=
    (RationalCone.checkCertificate_eq_true_iff (incidenceMatrix V) q (cutMatrix C) p w z r).mp hcert
  have hres : ∀ e : OrientedPair V, |cutResidualQ C q p w e| ≤ r := hres_raw
  have hcut := laminar_cut_sum_quartet_ge C w hw hlam hsep
  have hq_e₁ := cost_eq_of_hasEndpoints C q p w he₁
  have hq_e₂ := cost_eq_of_hasEndpoints C q p w he₂
  have hq_f₁ := cost_eq_of_hasEndpoints C q p w hf₁
  have hq_f₂ := cost_eq_of_hasEndpoints C q p w hf₂
  have he₁_ub : cutResidualQ C q p w e₁ ≤ r := (abs_le.mp (hres e₁)).2
  have he₂_ub : cutResidualQ C q p w e₂ ≤ r := (abs_le.mp (hres e₂)).2
  have hf₁_lb : -r ≤ cutResidualQ C q p w f₁ := (abs_le.mp (hres f₁)).1
  have hf₂_lb : -r ≤ cutResidualQ C q p w f₂ := (abs_le.mp (hres f₂)).1
  linarith

/-- Strict exchange in `q` for all orientations of a quartet `a b | c d` separated by `C j₀` in a laminar family when `4 * r < 2 * w j₀`. -/
theorem laminar_quartet_strict_exchange_oriented [Fintype V] [DecidableEq V] [Fintype k]
    (C : k → Finset V) (q : OrientedPair V → ℚ)
    (p : V → ℚ) (w : k → ℚ) (z : OrientedPair V → ℚ) (r : ℚ)
    (hcert : checkCutCertificate C q p w z r = true)
    (hlam : IsLaminar C)
    {a b c d : V} {j₀ : k} (hsep : SeparatesQuartet (C j₀) a b c d)
    {e₁ e₂ f₁ f₂ : OrientedPair V}
    (he₁ : HasEndpoints e₁ a b) (he₂ : HasEndpoints e₂ c d)
    (hf₁ : HasEndpoints f₁ a c) (hf₂ : HasEndpoints f₂ b d)
    (hgap : 4 * r < 2 * w j₀) :
    q e₁ + q e₂ < q f₁ + q f₂ := by
  have hmargin := laminar_quartet_margin_oriented C q p w z r hcert hlam hsep he₁ he₂ hf₁ hf₂
  linarith

/-- Suppose a laminar cut `C j₀` separates `a b | c d`. If `4 * r < 2 * w j₀`, the two exchanges are strict. -/
theorem laminar_quartet_strict_exchange [Fintype V] [DecidableEq V] [Fintype k]
    (C : k → Finset V) (q : OrientedPair V → ℚ)
    (p : V → ℚ) (w : k → ℚ) (z : OrientedPair V → ℚ) (r : ℚ)
    (hcert : checkCutCertificate C q p w z r = true)
    (hlam : IsLaminar C)
    {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {j₀ : k} (hsep : SeparatesQuartet (C j₀) a b c d)
    (hgap : 4 * r < 2 * w j₀) :
    q (mkPair a b hab) + q (mkPair c d hcd) < q (mkPair a c hac) + q (mkPair b d hbd) ∧
    q (mkPair a b hab) + q (mkPair c d hcd) < q (mkPair a d had) + q (mkPair b c hbc) := by
  constructor
  · exact laminar_quartet_strict_exchange_oriented C q p w z r hcert hlam hsep
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hgap
  · exact laminar_quartet_strict_exchange_oriented C q p w z r hcert hlam
      (separatesQuartet_comm_right hsep)
      (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hgap

end LaminarQuartetExchange

section ConcreteExample

/-- Laminar family of two cuts on four vertices: `{0, 1}` and `{0}`. -/
def exampleC : Fin 2 → Finset (Fin 4) :=
  ![{0, 1}, {0}]

/-- Vertex potential witness for the four-vertex example. -/
def exampleP : Fin 4 → ℚ :=
  ![-1, 0, 0, 0]

/-- Nonnegative cut weight witness for the four-vertex example. -/
def exampleW : Fin 2 → ℚ :=
  ![2, 0]

/-- Symmetric residual perturbation with sup norm `1 / 2` on the four-vertex example. -/
def exampleErr (e : OrientedPair (Fin 4)) : ℚ :=
  if (e.1 = (0, 2) ∨ e.1 = (2, 0) ∨ e.1 = (1, 3) ∨ e.1 = (3, 1)) then 1 / 2
  else if (e.1 = (0, 3) ∨ e.1 = (3, 0) ∨ e.1 = (1, 2) ∨ e.1 = (2, 1)) then -1 / 2
  else 0

/-- Rational cost function on oriented distinct pairs of `Fin 4`. -/
def exampleQ (e : OrientedPair (Fin 4)) : ℚ :=
  gaugeCutSum exampleC (-exampleP) exampleW e + exampleErr e

/-- Sparse rational dual witness on four arcs across the cut. -/
def exampleZ (e : OrientedPair (Fin 4)) : ℚ :=
  if e.1 = (0, 2) ∨ e.1 = (1, 3) then 1 / 4
  else if e.1 = (0, 3) ∨ e.1 = (1, 2) then -1 / 4
  else 0

/-- Certified minimax sup error for the four-vertex example. -/
def exampleR : ℚ :=
  1 / 2

#guard checkCutCertificate exampleC exampleQ exampleP exampleW exampleZ exampleR = true
#guard checkCutCertificate exampleC exampleQ exampleP exampleW exampleZ (1 / 4) = false
#guard checkCutCertificate exampleC exampleQ exampleP ![-1, 0] exampleZ exampleR = false
#guard checkCutCertificate exampleC exampleQ ![0, 0, 0, 0] exampleW exampleZ exampleR = false

/-- The cut family `exampleC` is laminar. -/
theorem example_isLaminar : IsLaminar exampleC := by
  intro j₁ j₂
  fin_cases j₁ <;> fin_cases j₂
  · exact Or.inr (Or.inl subset_rfl)
  · exact Or.inr (Or.inr (by decide))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inr (Or.inl subset_rfl)

private lemma sum_orientedPair_of_support4 (f : OrientedPair (Fin 4) → ℚ)
    (hf : ∀ e : OrientedPair (Fin 4),
      e.1 ≠ (0, 2) → e.1 ≠ (1, 3) → e.1 ≠ (0, 3) → e.1 ≠ (1, 2) → f e = 0) :
    ∑ e : OrientedPair (Fin 4), f e =
      f (mkPair 0 2 (by decide)) + f (mkPair 1 3 (by decide)) +
      f (mkPair 0 3 (by decide)) + f (mkPair 1 2 (by decide)) := by
  let e02 : OrientedPair (Fin 4) := mkPair 0 2 (by decide)
  let e13 : OrientedPair (Fin 4) := mkPair 1 3 (by decide)
  let e03 : OrientedPair (Fin 4) := mkPair 0 3 (by decide)
  let e12 : OrientedPair (Fin 4) := mkPair 1 2 (by decide)
  let s : Finset (OrientedPair (Fin 4)) := {e02, e13, e03, e12}
  have hsub : ∑ e : OrientedPair (Fin 4), f e = ∑ e ∈ s, f e := by
    symm
    refine Finset.sum_subset (Finset.subset_univ s) fun e _ hnot => ?_
    simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rcases hnot with ⟨h1, h2, h3, h4⟩
    exact hf e
      (fun h => h1 (Subtype.ext h))
      (fun h => h2 (Subtype.ext h))
      (fun h => h3 (Subtype.ext h))
      (fun h => h4 (Subtype.ext h))
  rw [hsub]
  have h1 : e02 ∉ ({e13, e03, e12} : Finset (OrientedPair (Fin 4))) := by decide
  have h2 : e13 ∉ ({e03, e12} : Finset (OrientedPair (Fin 4))) := by decide
  have h3 : e03 ∉ ({e12} : Finset (OrientedPair (Fin 4))) := by decide
  simp only [s, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_singleton]
  ring

private lemma exampleZ_eq_zero_of_ne (e : OrientedPair (Fin 4))
    (h1 : e.1 ≠ (0, 2)) (h2 : e.1 ≠ (1, 3)) (h3 : e.1 ≠ (0, 3)) (h4 : e.1 ≠ (1, 2)) :
    exampleZ e = 0 := by
  simp [exampleZ, h1, h2, h3, h4]

/-- The rational certificate shows exact minimax attainment at `1 / 2` and strict quartet exchange on `0 1 | 2 3`. -/
theorem example_exact_optimum_and_exchange :
    sInf { v : ℝ | ∃ (p' : Fin 4 → ℝ) (w' : Fin 2 → ℝ),
      (∀ j : Fin 2, 0 ≤ w' j) ∧
      v = ‖fun e : OrientedPair (Fin 4) => (exampleQ e : ℝ) - realGaugeCutSum exampleC p' w' e‖ } =
      (1 / 2 : ℝ) ∧
    exampleQ (mkPair 0 1 (by decide)) + exampleQ (mkPair 2 3 (by decide)) <
      exampleQ (mkPair 0 2 (by decide)) + exampleQ (mkPair 1 3 (by decide)) ∧
    exampleQ (mkPair 0 1 (by decide)) + exampleQ (mkPair 2 3 (by decide)) <
      exampleQ (mkPair 0 3 (by decide)) + exampleQ (mkPair 1 2 (by decide)) := by
  have hcert : checkCutCertificate exampleC exampleQ exampleP exampleW exampleZ exampleR = true := by
    rw [checkCutCertificate_eq_true_iff]
    refine ⟨by norm_num [exampleR], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      fin_cases j <;> norm_num [exampleW]
    · intro e
      have hdiff :
          exampleQ e + exampleP e.1.1 + exampleP e.1.2 -
            ∑ j : Fin 2, exampleW j * cutSemimetric (exampleC j) e.1.1 e.1.2 =
          exampleErr e := by
        simp only [exampleQ, gaugeCutSum, Pi.neg_apply]
        ring
      rw [hdiff]
      unfold exampleErr exampleR
      split_ifs <;> (simp [abs_eq_max_neg]; try norm_num)
    · funext v
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [sum_orientedPair_of_support4 _ fun e h1 h2 h3 h4 => by
        rw [exampleZ_eq_zero_of_ne e h1 h2 h3 h4, mul_zero]]
      fin_cases v <;>
        (simp [incidenceMatrix, mkPair, exampleZ]; norm_num)
    · intro j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [sum_orientedPair_of_support4 _ fun e h1 h2 h3 h4 => by
        rw [exampleZ_eq_zero_of_ne e h1 h2 h3 h4, mul_zero]]
      fin_cases j <;>
        (simp [cutMatrix, cutSemimetric, exampleC, mkPair, exampleZ]; norm_num)
    · rw [sum_orientedPair_of_support4 _ fun e h1 h2 h3 h4 => by
        rw [exampleZ_eq_zero_of_ne e h1 h2 h3 h4, abs_zero]]
      simp [mkPair, exampleZ, abs_eq_max_neg]
      norm_num
    · simp only [dotProduct]
      rw [sum_orientedPair_of_support4 _ fun e h1 h2 h3 h4 => by
        rw [exampleZ_eq_zero_of_ne e h1 h2 h3 h4, mul_zero]]
      simp [exampleQ, gaugeCutSum, exampleErr, exampleC, exampleP, exampleW, exampleZ, exampleR,
        cutSemimetric, mkPair, Fin.sum_univ_two]
      norm_num
  obtain ⟨_, _, _, _, _, hinf, _, _⟩ :=
    cut_certificate_exact_minimax exampleC exampleQ exampleP exampleW exampleZ exampleR hcert
  have hr : (exampleR : ℝ) = (1 / 2 : ℝ) := by
    norm_num [exampleR]
  rw [hr] at hinf
  have hsep : SeparatesQuartet (exampleC 0) 0 1 2 3 := by
    left
    decide
  have hgap : 4 * exampleR < 2 * exampleW 0 := by
    norm_num [exampleR, exampleW]
  obtain ⟨hex₁, hex₂⟩ :=
    laminar_quartet_strict_exchange exampleC exampleQ exampleP exampleW exampleZ exampleR
      hcert example_isLaminar
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hsep hgap
  exact ⟨hinf, hex₁, hex₂⟩

end ConcreteExample

end CutDictionary

#print axioms CutDictionary.checkCutCertificate_eq_true_iff
#print axioms CutDictionary.cut_certificate_exact_minimax
#print axioms CutDictionary.cut_dictionary_sparse_minimax
#print axioms CutDictionary.checkCutCertificate_zero_iff
#print axioms CutDictionary.zero_distance_iff_gauge_cut_sum
#print axioms CutDictionary.rational_gauge_cut_sum_iff_real_gauge_cut_sum
#print axioms CutDictionary.gauge_cut_sum_iff_dual_nonpos
#print axioms CutDictionary.cutSemimetric_quartet_eq_of_noncrossing
#print axioms CutDictionary.laminar_cut_sum_quartet_ge
#print axioms CutDictionary.laminar_quartet_margin_oriented
#print axioms CutDictionary.laminar_quartet_strict_exchange_oriented
#print axioms CutDictionary.laminar_quartet_strict_exchange
#print axioms CutDictionary.example_exact_optimum_and_exchange
