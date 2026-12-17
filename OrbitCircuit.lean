import OrbitMinimax
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Data.Real.Sign
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

open scoped BigOperators Matrix

namespace OrbitCircuit

section CircuitMinimax

variable {n m : Type*}

/-- A nonzero kernel vector `z` of `A` is a circuit if each kernel vector on a proper subset of
`Function.support z` is zero. -/
def IsCircuit [Fintype n] [Fintype m] (A : Matrix m n ℝ) (z : n → ℝ) : Prop :=
  A *ᵥ z = 0 ∧ z ≠ 0 ∧
    ∀ w : n → ℝ, A *ᵥ w = 0 → Function.support w ⊂ Function.support z → w = 0

private lemma sign_mul_sign_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    Real.sign x * Real.sign x = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero x hx with h | h <;> rw [h] <;> norm_num

private lemma abs_mul_sign (x : ℝ) : |x| * Real.sign x = x := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · rw [abs_of_neg hneg, Real.sign_of_neg hneg]
    ring
  · simp
  · rw [abs_of_pos hpos, Real.sign_of_pos hpos, mul_one]

private lemma abs_sign_of_ne_zero {x : ℝ} (hx : x ≠ 0) : |Real.sign x| = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero x hx with h | h <;> rw [h] <;> norm_num

/-- At a positive optimum, each optimal dual vector has l1 norm equal to one.
On each nonzero coordinate, the shifted residual is equal to the sup norm with the same sign. -/
theorem dual_extremality [Fintype n] [Fintype m]
    (A : Matrix m n ℝ) (c : n → ℝ) (y : m → ℝ) (z : n → ℝ)
    (hz_ker : A *ᵥ z = 0) (hz_l1 : ∑ j, |z j| ≤ 1)
    (heq : ‖EqualityOrbit.reweight A c y‖ = c ⬝ᵥ z)
    (hpos : 0 < ‖EqualityOrbit.reweight A c y‖) :
    (∑ j, |z j| = 1) ∧
    (∀ j, z j ≠ 0 →
      |EqualityOrbit.reweight A c y j| = ‖EqualityOrbit.reweight A c y‖ ∧
      EqualityOrbit.reweight A c y j = Real.sign (z j) * ‖EqualityOrbit.reweight A c y‖ ∧
      Real.sign (EqualityOrbit.reweight A c y j) = Real.sign (z j)) := by
  set r : n → ℝ := EqualityOrbit.reweight A c y
  set M : ℝ := ‖r‖
  have hrew : r ⬝ᵥ z = c ⬝ᵥ z := by
    simpa [r] using EqualityOrbit.obj_reweight A 0 c y z hz_ker
  have hterm : ∀ j : n, r j * z j ≤ M * |z j| := by
    intro j
    calc
      r j * z j ≤ |r j * z j| := le_abs_self _
      _ = |r j| * |z j| := abs_mul _ _
      _ = ‖r j‖ * |z j| := by rw [Real.norm_eq_abs]
      _ ≤ M * |z j| := mul_le_mul_of_nonneg_right (norm_le_pi_norm r j) (abs_nonneg _)
  have hsum_eq_M : ∑ j, r j * z j = M := by
    change r ⬝ᵥ z = M
    rw [hrew, heq]
  have hsum_le : ∑ j, r j * z j ≤ ∑ j, M * |z j| :=
    Finset.sum_le_sum fun j _ => hterm j
  have hsum_mul : ∑ j, M * |z j| = M * ∑ j, |z j| := by
    rw [← Finset.mul_sum]
  have hmul_le : M * ∑ j, |z j| ≤ M * 1 :=
    mul_le_mul_of_nonneg_left hz_l1 (norm_nonneg r)
  have hmul_eq : M * ∑ j, |z j| = M := by
    linarith [hsum_eq_M, hsum_le, hsum_mul, hmul_le]
  have hl1_eq : ∑ j, |z j| = 1 :=
    mul_left_cancel₀ hpos.ne' (by simpa [mul_one] using hmul_eq)
  have hsum_eq : ∑ j, r j * z j = ∑ j, M * |z j| := by
    linarith [hsum_eq_M, hsum_mul, hmul_eq]
  have hcoord : ∀ j : n, r j * z j = M * |z j| := fun j =>
    (Finset.sum_eq_sum_iff_of_le (fun i _ => hterm i)).mp hsum_eq j (Finset.mem_univ j)
  refine ⟨hl1_eq, fun j hzj => ?_⟩
  have hj := hcoord j
  rcases hzj.lt_or_lt with hneg | hposz
  · have hrj : r j = -M := by
      rw [abs_of_neg hneg] at hj
      exact mul_right_cancel₀ hzj (by linarith)
    refine ⟨?_, ?_, ?_⟩
    · rw [hrj, abs_neg, abs_of_pos hpos]
    · rw [hrj, Real.sign_of_neg hneg]
      ring
    · rw [hrj, Real.sign_of_neg (neg_lt_zero.mpr hpos), Real.sign_of_neg hneg]
  · have hrj : r j = M := by
      rw [abs_of_pos hposz] at hj
      exact mul_right_cancel₀ hzj (by linarith)
    refine ⟨?_, ?_, ?_⟩
    · rw [hrj, abs_of_pos hpos]
    · rw [hrj, Real.sign_of_pos hposz, one_mul]
    · rw [hrj, Real.sign_of_pos hpos, Real.sign_of_pos hposz]

/-- At a positive optimum, Caratheodory reduction gives an optimal circuit witness with a
maximum of `Fintype.card m + 1` nonzero coordinates. The kernel restriction on its support is
one-dimensional. -/
theorem exists_circuit_witness_of_pos [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (A : Matrix m n ℝ) (c : n → ℝ) (y : m → ℝ) (z₀ : n → ℝ)
    (hz₀_ker : A *ᵥ z₀ = 0) (hz₀_l1 : ∑ j, |z₀ j| ≤ 1)
    (heq₀ : ‖EqualityOrbit.reweight A c y‖ = c ⬝ᵥ z₀)
    (hpos : 0 < ‖EqualityOrbit.reweight A c y‖) :
    ∃ z : n → ℝ,
      A *ᵥ z = 0 ∧
      (∑ j, |z j| = 1) ∧
      ‖EqualityOrbit.reweight A c y‖ = c ⬝ᵥ z ∧
      Set.ncard {j : n | z j ≠ 0} ≤ Fintype.card m + 1 ∧
      (∀ j, z j ≠ 0 →
        |EqualityOrbit.reweight A c y j| = ‖EqualityOrbit.reweight A c y‖ ∧
        EqualityOrbit.reweight A c y j = Real.sign (z j) * ‖EqualityOrbit.reweight A c y‖ ∧
        Real.sign (EqualityOrbit.reweight A c y j) = Real.sign (z j)) ∧
      (∀ w : n → ℝ, A *ᵥ w = 0 → Function.support w ⊆ Function.support z → ∃ t : ℝ, w = t • z) ∧
      IsCircuit A z := by
  classical
  set r : n → ℝ := EqualityOrbit.reweight A c y
  set M : ℝ := ‖r‖
  obtain ⟨hz₀_l1_eq, hz₀_ext⟩ := dual_extremality A c y z₀ hz₀_ker hz₀_l1 heq₀ hpos
  let v : n → (m → ℝ) := fun j i => Real.sign (z₀ j) * A i j
  let F₀ : Finset n := Finset.univ.filter fun j => z₀ j ≠ 0
  have hF₀_sum : ∑ j ∈ F₀, |z₀ j| = 1 := by
    rw [← hz₀_l1_eq]
    refine Finset.sum_subset (Finset.subset_univ F₀) fun j _ hj => ?_
    have hz0 : z₀ j = 0 := by simpa [F₀] using hj
    simp [hz0]
  have hF₀_zero : ∑ j ∈ F₀, |z₀ j| • v j = 0 := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v]
    have hterm : ∀ j : n, |z₀ j| * (Real.sign (z₀ j) * A i j) = A i j * z₀ j := by
      intro j
      calc
        |z₀ j| * (Real.sign (z₀ j) * A i j)
            = A i j * (|z₀ j| * Real.sign (z₀ j)) := by ring
        _ = A i j * z₀ j := by rw [abs_mul_sign]
    simp_rw [hterm]
    have hfull : ∑ j ∈ F₀, A i j * z₀ j = ∑ j : n, A i j * z₀ j := by
      refine Finset.sum_subset (Finset.subset_univ F₀) fun j _ hj => ?_
      have hz0 : z₀ j = 0 := by simpa [F₀] using hj
      simp [hz0]
    rw [hfull]
    exact congrFun hz₀_ker i
  have h0_mem : (0 : m → ℝ) ∈ convexHull ℝ (v '' Function.support z₀) := by
    rw [← hF₀_zero]
    refine (convex_convexHull ℝ (v '' Function.support z₀)).sum_mem
      (fun j _ => abs_nonneg (z₀ j)) hF₀_sum ?_
    intro j hj
    exact subset_convexHull ℝ _ ⟨j, by simpa [F₀, Function.mem_support] using hj, rfl⟩
  obtain ⟨ι, hι_fin, p, w, hp_range, hp_ind, hw_pos, hw_sum, hp_zero⟩ :=
    eq_pos_convex_span_of_mem_convexHull h0_mem
  have hchoose : ∀ k : ι, ∃ j : n, z₀ j ≠ 0 ∧ v j = p k := fun k => by
    obtain ⟨j, hj, hjp⟩ := hp_range ⟨k, rfl⟩
    exact ⟨j, hj, hjp⟩
  let idx : ι → n := fun k => (hchoose k).choose
  have hidx_ne : ∀ k : ι, z₀ (idx k) ≠ 0 := fun k => (hchoose k).choose_spec.1
  have hidx_eq : ∀ k : ι, v (idx k) = p k := fun k => (hchoose k).choose_spec.2
  have hidx_inj : Function.Injective idx := by
    intro k₁ k₂ h
    apply hp_ind.injective
    rw [← hidx_eq k₁, ← hidx_eq k₂, h]
  let T : Finset n := Finset.univ.image idx
  let z : n → ℝ := fun j =>
    if hj : ∃ k : ι, idx k = j then w hj.choose * Real.sign (z₀ j) else 0
  have hz_at : ∀ k : ι, z (idx k) = w k * Real.sign (z₀ (idx k)) := by
    intro k
    have hex : ∃ k' : ι, idx k' = idx k := ⟨k, rfl⟩
    dsimp [z]
    rw [dif_pos hex, hidx_inj hex.choose_spec]
  have hz_off : ∀ j : n, j ∉ T → z j = 0 := by
    intro j hj
    have hnot : ¬ ∃ k : ι, idx k = j := by
      simpa [T] using hj
    dsimp [z]
    rw [dif_neg hnot]
  have hsupp_eq : Function.support z = (T : Set n) := by
    ext j
    simp only [Function.mem_support, Finset.mem_coe, T, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · intro hzj
      by_contra hnot
      exact hzj (hz_off j (by simpa [T] using hnot))
    · rintro ⟨k, rfl⟩
      rw [hz_at k]
      exact mul_ne_zero (hw_pos k).ne' (Real.sign_eq_zero_iff.not.mpr (hidx_ne k))
  have hz_ker : A *ᵥ z = 0 := by
    ext i
    change ∑ j : n, A i j * z j = 0
    have hsub : ∑ j : n, A i j * z j = ∑ j ∈ T, A i j * z j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ T) fun j _ hj => ?_
      rw [hz_off j hj, mul_zero]
    rw [hsub, Finset.sum_image (fun a _ b _ h => hidx_inj h)]
    have hsum_p : ∑ k : ι, A i (idx k) * z (idx k) = (∑ k : ι, w k • p k) i := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hz_at k, ← hidx_eq k]
      dsimp [v]
      ring
    rw [hsum_p, hp_zero, Pi.zero_apply]
  have hz_l1 : ∑ j : n, |z j| = 1 := by
    have hsub : ∑ j : n, |z j| = ∑ j ∈ T, |z j| := by
      symm
      refine Finset.sum_subset (Finset.subset_univ T) fun j _ hj => ?_
      rw [hz_off j hj, abs_zero]
    rw [hsub, Finset.sum_image (fun a _ b _ h => hidx_inj h)]
    calc
      ∑ k : ι, |z (idx k)|
          = ∑ k : ι, w k := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [hz_at k, abs_mul, abs_of_pos (hw_pos k), abs_sign_of_ne_zero (hidx_ne k),
                mul_one]
      _ = 1 := hw_sum
  have hz_eq : M = c ⬝ᵥ z := by
    have hrew : r ⬝ᵥ z = c ⬝ᵥ z := by
      simpa [r] using EqualityOrbit.obj_reweight A 0 c y z hz_ker
    rw [← hrew]
    change M = ∑ j : n, r j * z j
    have hsub : ∑ j : n, r j * z j = ∑ j ∈ T, r j * z j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ T) fun j _ hj => ?_
      rw [hz_off j hj, mul_zero]
    rw [hsub, Finset.sum_image (fun a _ b _ h => hidx_inj h)]
    have hterm : ∑ k : ι, r (idx k) * z (idx k) = ∑ k : ι, M * w k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hrk : r (idx k) = Real.sign (z₀ (idx k)) * M := (hz₀_ext (idx k) (hidx_ne k)).2.1
      rw [hrk, hz_at k]
      calc
        Real.sign (z₀ (idx k)) * M * (w k * Real.sign (z₀ (idx k)))
            = M * w k * (Real.sign (z₀ (idx k)) * Real.sign (z₀ (idx k))) := by ring
        _ = M * w k := by rw [sign_mul_sign_of_ne_zero (hidx_ne k), mul_one]
    rw [hterm, ← Finset.mul_sum, hw_sum, mul_one]
  have hz_card : Set.ncard {j : n | z j ≠ 0} ≤ Fintype.card m + 1 := by
    change Set.ncard (Function.support z) ≤ Fintype.card m + 1
    rw [hsupp_eq, Set.ncard_coe_Finset]
    have hT_card : T.card = Fintype.card ι := by
      rw [Finset.card_image_of_injective Finset.univ hidx_inj, Finset.card_univ]
    rw [hT_card]
    calc
      Fintype.card ι
          ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range p)) + 1 := hp_ind.card_le_finrank_succ
      _ ≤ Module.finrank ℝ (m → ℝ) + 1 :=
          Nat.add_le_add_right (Submodule.finrank_le _) 1
      _ = Fintype.card m + 1 := by rw [Module.finrank_pi]
  have hz_ext := (dual_extremality A c y z hz_ker (le_of_eq hz_l1) hz_eq hpos).2
  have hz_slice :
      ∀ u : n → ℝ, A *ᵥ u = 0 → Function.support u ⊆ Function.support z →
        ∃ t : ℝ, u = t • z := by
    intro u hu_ker hu_sub
    have hu_off : ∀ j : n, j ∉ T → u j = 0 := by
      intro j hj
      exact Classical.byContradiction fun huj => by
        have hmem : j ∈ (T : Set n) := by
          rw [← hsupp_eq]
          exact hu_sub huj
        exact hj (Finset.mem_coe.mp hmem)
    let α : ι → ℝ := fun k => u (idx k) * Real.sign (z₀ (idx k))
    have hα_zero : ∑ k : ι, α k • p k = 0 := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hterm : ∀ k : ι, α k * p k i = A i (idx k) * u (idx k) := by
        intro k
        rw [← hidx_eq k]
        dsimp [α, v]
        calc
          u (idx k) * Real.sign (z₀ (idx k)) * (Real.sign (z₀ (idx k)) * A i (idx k))
              = A i (idx k) * u (idx k) *
                  (Real.sign (z₀ (idx k)) * Real.sign (z₀ (idx k))) := by ring
          _ = A i (idx k) * u (idx k) := by rw [sign_mul_sign_of_ne_zero (hidx_ne k), mul_one]
      simp_rw [hterm]
      rw [← Finset.sum_image (f := fun j => A i j * u j) (fun a _ b _ h => hidx_inj h)]
      have hfull : ∑ j ∈ T, A i j * u j = ∑ j : n, A i j * u j := by
        refine Finset.sum_subset (Finset.subset_univ T) fun j _ hj => ?_
        rw [hu_off j hj, mul_zero]
      rw [hfull]
      exact congrFun hu_ker i
    let t : ℝ := ∑ k : ι, α k
    let β : ι → ℝ := fun k => α k - t * w k
    have hβ_sum : ∑ k : ι, β k = 0 := by
      simp [β, Finset.sum_sub_distrib, ← Finset.mul_sum, hw_sum, t]
    have hβ_lin : ∑ k : ι, β k • p k = 0 := by
      calc
        ∑ k : ι, β k • p k
            = ∑ k : ι, (α k • p k - (t * w k) • p k) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                dsimp [β]
                rw [sub_smul]
        _ = (∑ k : ι, α k • p k) - ∑ k : ι, t • (w k • p k) := by
              rw [Finset.sum_sub_distrib]
              congr 1
              refine Finset.sum_congr rfl fun k _ => mul_smul t (w k) (p k)
        _ = (∑ k : ι, α k • p k) - t • ∑ k : ι, w k • p k := by rw [← Finset.smul_sum]
        _ = 0 := by rw [hα_zero, hp_zero, smul_zero, sub_zero]
    have hβ_vsub : Finset.univ.weightedVSub p β = 0 := by
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero Finset.univ β p hβ_sum 0,
        Finset.weightedVSubOfPoint_apply]
      simpa using hβ_lin
    have hβ_zero : ∀ k : ι, β k = 0 :=
      (affineIndependent_iff_of_fintype ℝ p).mp hp_ind β hβ_sum hβ_vsub
    refine ⟨t, ?_⟩
    funext j
    by_cases hj : j ∈ T
    · rcases Finset.mem_image.mp hj with ⟨k, _, rfl⟩
      have hαk : α k = t * w k := sub_eq_zero.mp (hβ_zero k)
      change u (idx k) = t * z (idx k)
      rw [hz_at k]
      calc
        u (idx k)
            = u (idx k) * (Real.sign (z₀ (idx k)) * Real.sign (z₀ (idx k))) := by
                rw [sign_mul_sign_of_ne_zero (hidx_ne k), mul_one]
        _ = α k * Real.sign (z₀ (idx k)) := by dsimp [α]; ring
        _ = t * (w k * Real.sign (z₀ (idx k))) := by rw [hαk]; ring
    · change u j = t * z j
      rw [hu_off j hj, hz_off j hj, mul_zero]
  have hz_ne : z ≠ 0 := by
    intro hzero
    have : ∑ j : n, |z j| = 0 := by simp [hzero]
    linarith [hz_l1, this]
  have hz_circuit : IsCircuit A z := by
    refine ⟨hz_ker, hz_ne, fun u hu_ker hu_ssub => ?_⟩
    obtain ⟨t, rfl⟩ := hz_slice u hu_ker hu_ssub.subset
    obtain ⟨j₀, hj₀_z, hj₀_u⟩ := Set.exists_of_ssubset hu_ssub
    have hzero : t * z j₀ = 0 := not_not.mp hj₀_u
    have ht : t = 0 := (mul_eq_zero.mp hzero).resolve_right hj₀_z
    simp [ht]
  exact ⟨z, hz_ker, hz_l1, hz_eq, hz_card, hz_ext, hz_slice, hz_circuit⟩

/-- At zero optimum, the zero vector is a sparse dual witness with empty support. -/
theorem zero_witness_of_zero [Fintype n] [Fintype m]
    (A : Matrix m n ℝ) (c : n → ℝ) (y : m → ℝ)
    (hzero : ‖EqualityOrbit.reweight A c y‖ = 0) :
    A *ᵥ (0 : n → ℝ) = 0 ∧
    (∑ j : n, |(0 : n → ℝ) j| ≤ 1) ∧
    ‖EqualityOrbit.reweight A c y‖ = c ⬝ᵥ (0 : n → ℝ) ∧
    Set.ncard {j : n | (0 : n → ℝ) j ≠ 0} ≤ Fintype.card m + 1 ∧
    (∀ w : n → ℝ, A *ᵥ w = 0 → Function.support w ⊂ Function.support (0 : n → ℝ) → w = 0) := by
  refine ⟨Matrix.mulVec_zero A, ?_, ?_, ?_, ?_⟩
  · simp
  · simp [hzero]
  · simp
  · intro w _ hssub
    obtain ⟨j, hj, _⟩ := Set.exists_of_ssubset hssub
    exact (hj rfl).elim

/-- Each gauge orbit has a primal witness `y` and a sparse dual witness `z` with equal values.
At a positive optimum, `z` is an extremal circuit witness. -/
theorem exists_sparse_minimax_witnesses [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (A : Matrix m n ℝ) (c : n → ℝ) :
    ∃ (y : m → ℝ) (z : n → ℝ),
      A *ᵥ z = 0 ∧
      (∑ j, |z j| ≤ 1) ∧
      ‖EqualityOrbit.reweight A c y‖ = c ⬝ᵥ z ∧
      Set.ncard {j : n | z j ≠ 0} ≤ Fintype.card m + 1 ∧
      (∀ w : n → ℝ, A *ᵥ w = 0 → Function.support w ⊂ Function.support z → w = 0) ∧
      (0 < ‖EqualityOrbit.reweight A c y‖ →
        (∑ j, |z j| = 1) ∧
        (∀ j, z j ≠ 0 →
          |EqualityOrbit.reweight A c y j| = ‖EqualityOrbit.reweight A c y‖ ∧
          EqualityOrbit.reweight A c y j = Real.sign (z j) * ‖EqualityOrbit.reweight A c y‖ ∧
          Real.sign (EqualityOrbit.reweight A c y j) = Real.sign (z j)) ∧
        IsCircuit A z) := by
  obtain ⟨y, z₀, hz₀_ker, hz₀_l1, heq₀⟩ := OrbitMinimax.exists_minimax_witnesses A c
  rcases eq_or_lt_of_le (norm_nonneg (EqualityOrbit.reweight A c y)) with hzero | hpos
  · have hzero' : ‖EqualityOrbit.reweight A c y‖ = 0 := hzero.symm
    obtain ⟨hker, hl1, heq, hcard, hmin⟩ := zero_witness_of_zero A c y hzero'
    refine ⟨y, 0, hker, hl1, heq, hcard, hmin, fun hlt => ?_⟩
    exact (hlt.ne' hzero').elim
  · obtain ⟨z, hker, hl1_eq, heq, hcard, hext, _, hcirc⟩ :=
      exists_circuit_witness_of_pos A c y z₀ hz₀_ker hz₀_l1 heq₀ hpos
    exact ⟨y, z, hker, le_of_eq hl1_eq, heq, hcard, hcirc.2.2,
      fun _ => ⟨hl1_eq, hext, hcirc⟩⟩

/-- The sparse witnesses `y` and `z` give the minimum sup norm, the maximum dual value, and a
circuit witness at a positive optimum. -/
theorem orbit_minimax_circuit [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (A : Matrix m n ℝ) (c : n → ℝ) :
    ∃ (y : m → ℝ) (z : n → ℝ),
      A *ᵥ z = 0 ∧
      (∑ j, |z j| ≤ 1) ∧
      ‖EqualityOrbit.reweight A c y‖ = c ⬝ᵥ z ∧
      Set.ncard {j : n | z j ≠ 0} ≤ Fintype.card m + 1 ∧
      (∀ y' : m → ℝ, ‖EqualityOrbit.reweight A c y‖ ≤ ‖EqualityOrbit.reweight A c y'‖) ∧
      (∀ z' : n → ℝ, A *ᵥ z' = 0 → (∑ j, |z' j| ≤ 1) → c ⬝ᵥ z' ≤ c ⬝ᵥ z) ∧
      (∀ w : n → ℝ, A *ᵥ w = 0 → Function.support w ⊂ Function.support z → w = 0) ∧
      (0 < ‖EqualityOrbit.reweight A c y‖ →
        (∑ j, |z j| = 1) ∧
        (∀ j, z j ≠ 0 →
          |EqualityOrbit.reweight A c y j| = ‖EqualityOrbit.reweight A c y‖ ∧
          EqualityOrbit.reweight A c y j = Real.sign (z j) * ‖EqualityOrbit.reweight A c y‖ ∧
          Real.sign (EqualityOrbit.reweight A c y j) = Real.sign (z j)) ∧
        IsCircuit A z) := by
  obtain ⟨y, z, hz_ker, hz_l1, heq, hcard, hmin_supp, hpos_props⟩ :=
    exists_sparse_minimax_witnesses A c
  refine ⟨y, z, hz_ker, hz_l1, heq, hcard, ?_, ?_, hmin_supp, hpos_props⟩
  · intro y'
    rw [heq]
    exact OrbitMinimax.weak_duality A c y' z hz_ker hz_l1
  · intro z' hz'_ker hz'_l1
    rw [← heq]
    exact OrbitMinimax.weak_duality A c y z' hz'_ker hz'_l1

end CircuitMinimax

end OrbitCircuit

#print axioms OrbitCircuit.dual_extremality
#print axioms OrbitCircuit.exists_circuit_witness_of_pos
#print axioms OrbitCircuit.zero_witness_of_zero
#print axioms OrbitCircuit.exists_sparse_minimax_witnesses
#print axioms OrbitCircuit.orbit_minimax_circuit
