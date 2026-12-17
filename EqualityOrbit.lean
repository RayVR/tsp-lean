import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators Matrix InnerProductSpace

namespace EqualityOrbit

section GeneralOrbit

variable {m n : Type*}

/-- Add the vector `Aᵀ *ᵥ y` to the costs. -/
def reweight [Fintype m] (A : Matrix m n ℝ) (c : n → ℝ) (y : m → ℝ) : n → ℝ :=
  c + Aᵀ *ᵥ y

theorem reweight_zero [Fintype m] (A : Matrix m n ℝ) (c : n → ℝ) :
    reweight A c 0 = c := by
  simp only [reweight, Matrix.mulVec_zero, add_zero]

theorem reweight_add [Fintype m] (A : Matrix m n ℝ) (c : n → ℝ) (y₁ y₂ : m → ℝ) :
    reweight A (reweight A c y₁) y₂ = reweight A c (y₁ + y₂) := by
  simp only [reweight, Matrix.mulVec_add, add_assoc]

/-- Adjoint identity between the matrix product and the transpose product. -/
theorem dotProduct_transpose_mulVec [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (y : m → ℝ) (x : n → ℝ) :
    (Aᵀ *ᵥ y) ⬝ᵥ x = y ⬝ᵥ (A *ᵥ x) := by
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]

/-- If `A *ᵥ x = b`, the new objective adds the constant `y ⬝ᵥ b`. -/
theorem obj_reweight [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (y : m → ℝ) (x : n → ℝ)
    (hx : A *ᵥ x = b) :
    reweight A c y ⬝ᵥ x = c ⬝ᵥ x + y ⬝ᵥ b := by
  unfold reweight
  rw [add_dotProduct, dotProduct_transpose_mulVec, hx]

/-- The shift by `Aᵀ *ᵥ y` keeps all feasible cost gaps. -/
theorem gap_reweight [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (F : Set (n → ℝ))
    (hF : ∀ x ∈ F, A *ᵥ x = b) (c : n → ℝ) (y : m → ℝ)
    {x₁ x₂ : n → ℝ} (hx₁ : x₁ ∈ F) (hx₂ : x₂ ∈ F) :
    reweight A c y ⬝ᵥ x₁ - reweight A c y ⬝ᵥ x₂ = c ⬝ᵥ x₁ - c ⬝ᵥ x₂ := by
  rw [obj_reweight A b c y x₁ (hF x₁ hx₁), obj_reweight A b c y x₂ (hF x₂ hx₂)]
  ring

/-- The inner product of a shifted cost with a feasible difference stays unchanged. -/
theorem reweight_dot_sub [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (F : Set (n → ℝ))
    (hF : ∀ x ∈ F, A *ᵥ x = b) (c : n → ℝ) (y : m → ℝ)
    {x₁ x₂ : n → ℝ} (hx₁ : x₁ ∈ F) (hx₂ : x₂ ∈ F) :
    reweight A c y ⬝ᵥ (x₁ - x₂) = c ⬝ᵥ (x₁ - x₂) := by
  rw [dotProduct_sub, dotProduct_sub]
  exact gap_reweight A b F hF c y hx₁ hx₂

/-- A vector `x` is optimal for `c` on `F` when `x` is in `F` and minimizes `c ⬝ᵥ ·`. -/
def IsOpt [Fintype n] (F : Set (n → ℝ)) (c : n → ℝ) (x : n → ℝ) : Prop :=
  x ∈ F ∧ ∀ x' ∈ F, c ⬝ᵥ x ≤ c ⬝ᵥ x'

/-- Orbit shifts keep the set of optimal solutions on `F`. -/
theorem isOpt_reweight_iff [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (F : Set (n → ℝ))
    (hF : ∀ z ∈ F, A *ᵥ z = b) (c : n → ℝ) (y : m → ℝ) (x : n → ℝ) :
    IsOpt F (reweight A c y) x ↔ IsOpt F c x := by
  constructor <;> rintro ⟨hx, hmin⟩ <;> refine ⟨hx, fun x' hx' => ?_⟩
  · have hgap := gap_reweight A b F hF c y hx hx'
    have hle := hmin x' hx'
    linarith only [hgap, hle]
  · have hgap := gap_reweight A b F hF c y hx hx'
    have hle := hmin x' hx'
    linarith only [hgap, hle]

end GeneralOrbit

section ExclusionAndResidualSupport

variable {m n : Type*}

/-- If each feasible vector with property `P` permits an improvement, no optimum has property `P`. -/
theorem exclude_of_exchange [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (F : Set (n → ℝ))
    (hF : ∀ z ∈ F, A *ᵥ z = b) (c : n → ℝ) (y : m → ℝ)
    (P : (n → ℝ) → Prop)
    (hex : ∀ x ∈ F, P x → ∃ x' ∈ F, reweight A c y ⬝ᵥ (x' - x) < 0)
    {x : n → ℝ} (hx : IsOpt F c x) : ¬ P x := by
  intro hP
  obtain ⟨x', hx', hlt⟩ := hex x hx.1 hP
  rw [reweight_dot_sub A b F hF c y hx' hx.1, dotProduct_sub] at hlt
  linarith only [hlt, hx.2 x' hx']

/-- A feasible exchange excludes a coordinate. -/
theorem exclude_coord_of_exchange [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (F : Set (n → ℝ))
    (hF : ∀ z ∈ F, A *ᵥ z = b) (c : n → ℝ) (y : m → ℝ) (i : n)
    (hex : ∀ x ∈ F, x i ≠ 0 → ∃ x' ∈ F, reweight A c y ⬝ᵥ (x' - x) < 0)
    {x : n → ℝ} (hx : IsOpt F c x) : x i = 0 := by
  by_contra hne
  exact exclude_of_exchange A b F hF c y (fun z => z i ≠ 0) hex hx hne

/-- A feasible exchange fixes a coordinate. -/
theorem fix_coord_of_exchange [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (F : Set (n → ℝ))
    (hF : ∀ z ∈ F, A *ᵥ z = b) (c : n → ℝ) (y : m → ℝ) (i : n) (v : ℝ)
    (hex : ∀ x ∈ F, x i ≠ v → ∃ x' ∈ F, reweight A c y ⬝ᵥ (x' - x) < 0)
    {x : n → ℝ} (hx : IsOpt F c x) : x i = v := by
  by_contra hne
  exact exclude_of_exchange A b F hF c y (fun z => z i ≠ v) hex hx hne

/-- A nonnegative cost in the orbit with zero value on `x₀` certifies optimality of `x₀`. -/
theorem isOpt_of_zero_residual [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (F : Set (n → ℝ))
    (hF : ∀ z ∈ F, A *ᵥ z = b) (hnonneg : ∀ z ∈ F, ∀ i, 0 ≤ z i)
    (c : n → ℝ) (y : m → ℝ) (hr : ∀ i, 0 ≤ reweight A c y i)
    {x₀ : n → ℝ} (hx0 : x₀ ∈ F) (hzero : reweight A c y ⬝ᵥ x₀ = 0) :
    IsOpt F c x₀ := by
  rw [← isOpt_reweight_iff A b F hF c y x₀]
  refine ⟨hx0, fun x' hx' => ?_⟩
  rw [hzero]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hr i) (hnonneg x' hx' i)

/-- Residual support bound for nonnegative coordinates and nonnegative shifted costs. -/
theorem residual_support_card_bound [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (F : Set (n → ℝ))
    (hF : ∀ z ∈ F, A *ᵥ z = b) (c : n → ℝ) (y : m → ℝ)
    (hr : ∀ i, 0 ≤ reweight A c y i)
    {x₀ x : n → ℝ} (hx0 : x₀ ∈ F) (hx : IsOpt F c x)
    (hx_nonneg : ∀ i, 0 ≤ x i)
    {τ δ : ℝ} (hδ : 0 ≤ δ)
    (S : Finset n) (hS : ∀ i ∈ S, τ ≤ reweight A c y i ∧ δ ≤ x i) :
    (S.card : ℝ) * (τ * δ) ≤ reweight A c y ⬝ᵥ x₀ := by
  have hle : reweight A c y ⬝ᵥ x ≤ reweight A c y ⬝ᵥ x₀ :=
    ((isOpt_reweight_iff A b F hF c y x).mpr hx).2 x₀ hx0
  have hcard : (S.card : ℝ) * (τ * δ) = ∑ _i ∈ S, (τ * δ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have hsum1 : ∑ _i ∈ S, (τ * δ) ≤ ∑ i ∈ S, reweight A c y i * x i := by
    refine Finset.sum_le_sum fun i hi => ?_
    exact mul_le_mul (hS i hi).1 (hS i hi).2 hδ (hr i)
  have hsum2 : ∑ i ∈ S, reweight A c y i * x i ≤ reweight A c y ⬝ᵥ x :=
    Finset.sum_le_univ_sum_of_nonneg fun i => mul_nonneg (hr i) (hx_nonneg i)
  exact hcard.trans_le (hsum1.trans (hsum2.trans hle))

/-- At zero witness residual, each optimum has zero coordinates at all positive residual entries. -/
theorem support_subset_zero_residual [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (F : Set (n → ℝ))
    (hF : ∀ z ∈ F, A *ᵥ z = b) (c : n → ℝ) (y : m → ℝ)
    (hr : ∀ i, 0 ≤ reweight A c y i)
    {x₀ x : n → ℝ} (hx0 : x₀ ∈ F) (hzero : reweight A c y ⬝ᵥ x₀ = 0)
    (hx : IsOpt F c x) (hx_nonneg : ∀ i, 0 ≤ x i)
    {i : n} (hpos : 0 < reweight A c y i) : x i = 0 := by
  have hle : reweight A c y ⬝ᵥ x ≤ 0 := by
    rw [← hzero]
    exact ((isOpt_reweight_iff A b F hF c y x).mpr hx).2 x₀ hx0
  have hterm : reweight A c y i * x i ≤ reweight A c y ⬝ᵥ x :=
    Finset.single_le_sum (fun j _ => mul_nonneg (hr j) (hx_nonneg j)) (Finset.mem_univ i)
  by_contra hne
  have hxpos : 0 < x i := lt_of_le_of_ne (hx_nonneg i) (Ne.symm hne)
  have hmul : 0 < reweight A c y i * x i := mul_pos hpos hxpos
  linarith only [hterm, hle, hmul]

/-- A witness residual below `r i * δ` implies `x i < δ` in each optimum. -/
theorem exclude_coord_of_residual_gap [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (F : Set (n → ℝ))
    (hF : ∀ z ∈ F, A *ᵥ z = b) (c : n → ℝ) (y : m → ℝ)
    (hr : ∀ i, 0 ≤ reweight A c y i)
    {x₀ x : n → ℝ} (hx0 : x₀ ∈ F) (hx : IsOpt F c x)
    (hx_nonneg : ∀ i, 0 ≤ x i)
    {i : n} {δ : ℝ}
    (hgap : reweight A c y ⬝ᵥ x₀ < reweight A c y i * δ) :
    x i < δ := by
  by_contra hnot
  have hle : δ ≤ x i := not_lt.mp hnot
  have hopt : reweight A c y ⬝ᵥ x ≤ reweight A c y ⬝ᵥ x₀ :=
    ((isOpt_reweight_iff A b F hF c y x).mpr hx).2 x₀ hx0
  have hterm : reweight A c y i * x i ≤ reweight A c y ⬝ᵥ x :=
    Finset.single_le_sum (fun j _ => mul_nonneg (hr j) (hx_nonneg j)) (Finset.mem_univ i)
  have hmul : reweight A c y i * δ ≤ reweight A c y i * x i :=
    mul_le_mul_of_nonneg_left hle (hr i)
  linarith only [hopt, hterm, hmul, hgap]

/-- Nonnegative box slack of a vector `x` in `[0, 1]^n` relative to a signed residual `r`. -/
def boxSlack [Fintype n] (r x : n → ℝ) : ℝ :=
  ∑ i, (max (r i) 0 * x i + max (-r i) 0 * (1 - x i))

private lemma boxSlack_term (a t : ℝ) :
    max a 0 * t + max (-a) 0 * (1 - t) - max (-a) 0 = a * t := by
  rcases le_total a 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith only [h] : 0 ≤ -a)]
    ring
  · rw [max_eq_left h, max_eq_right (by linarith only [h] : -a ≤ 0)]
    ring

private lemma boxSlack_term_nonneg (a t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    0 ≤ max a 0 * t + max (-a) 0 * (1 - t) :=
  add_nonneg (mul_nonneg (le_max_right a 0) h0)
    (mul_nonneg (le_max_right (-a) 0) (sub_nonneg.mpr h1))

/-- Each linear objective equals the box slack minus the sum of negative residual parts. -/
theorem dotProduct_eq_boxSlack_sub [Fintype n] (r x : n → ℝ) :
    r ⬝ᵥ x = boxSlack r x - ∑ i, max (-r i) 0 := by
  unfold dotProduct boxSlack
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (boxSlack_term (r i) (x i)).symm

/-- Each optimum minimizes `boxSlack` relative to each feasible witness `x₀`. -/
theorem boxSlack_le_of_isOpt [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (F : Set (n → ℝ))
    (hF : ∀ z ∈ F, A *ᵥ z = b) (c : n → ℝ) (y : m → ℝ)
    {x₀ x : n → ℝ} (hx0 : x₀ ∈ F) (hx : IsOpt F c x) :
    boxSlack (reweight A c y) x ≤ boxSlack (reweight A c y) x₀ := by
  have hopt : reweight A c y ⬝ᵥ x ≤ reweight A c y ⬝ᵥ x₀ :=
    ((isOpt_reweight_iff A b F hF c y x).mpr hx).2 x₀ hx0
  rw [dotProduct_eq_boxSlack_sub, dotProduct_eq_boxSlack_sub] at hopt
  linarith only [hopt]

/-- Zero box slack certifies optimality for a feasible set in `[0,1]^n`. -/
theorem isOpt_of_zero_boxSlack [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (F : Set (n → ℝ))
    (hF : ∀ z ∈ F, A *ᵥ z = b)
    (hbox : ∀ z ∈ F, ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (c : n → ℝ) (y : m → ℝ)
    {x₀ : n → ℝ} (hx0 : x₀ ∈ F)
    (hzero : boxSlack (reweight A c y) x₀ = 0) :
    IsOpt F c x₀ := by
  rw [← isOpt_reweight_iff A b F hF c y x₀]
  refine ⟨hx0, fun x' hx' => ?_⟩
  rw [dotProduct_eq_boxSlack_sub, dotProduct_eq_boxSlack_sub, hzero]
  have hnn : 0 ≤ boxSlack (reweight A c y) x' :=
    Finset.sum_nonneg fun i _ =>
      boxSlack_term_nonneg (reweight A c y i) (x' i) (hbox x' hx' i).1 (hbox x' hx' i).2
  linarith only [hnn]

/-- Box-slack exclusion certificate for a binary coordinate. -/
theorem exclude_binary_of_boxSlack [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (F : Set (n → ℝ))
    (hF : ∀ z ∈ F, A *ᵥ z = b) (c : n → ℝ) (y : m → ℝ)
    {x₀ x : n → ℝ} (hx0 : x₀ ∈ F) (hx : IsOpt F c x)
    (hbox : ∀ j, 0 ≤ x j ∧ x j ≤ 1)
    {i : n} (hbin : x i = 0 ∨ x i = 1)
    (hgap : boxSlack (reweight A c y) x₀ < reweight A c y i) :
    x i = 0 := by
  rcases hbin with h0 | h1
  · exact h0
  · exfalso
    have hle := boxSlack_le_of_isOpt A b F hF c y hx0 hx
    have hterm :
        max (reweight A c y i) 0 * x i + max (-reweight A c y i) 0 * (1 - x i) ≤
          boxSlack (reweight A c y) x :=
      Finset.single_le_sum
        (fun j _ => boxSlack_term_nonneg (reweight A c y j) (x j) (hbox j).1 (hbox j).2)
        (Finset.mem_univ i)
    have hge : reweight A c y i ≤
        max (reweight A c y i) 0 * x i + max (-reweight A c y i) 0 * (1 - x i) := by
      rw [h1]
      have hm := le_max_left (reweight A c y i) 0
      linarith only [hm]
    linarith only [hle, hterm, hge, hgap]

/-- Box-slack certificate that fixes a binary coordinate. -/
theorem fix_binary_of_boxSlack [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (F : Set (n → ℝ))
    (hF : ∀ z ∈ F, A *ᵥ z = b) (c : n → ℝ) (y : m → ℝ)
    {x₀ x : n → ℝ} (hx0 : x₀ ∈ F) (hx : IsOpt F c x)
    (hbox : ∀ j, 0 ≤ x j ∧ x j ≤ 1)
    {i : n} (hbin : x i = 0 ∨ x i = 1)
    (hgap : boxSlack (reweight A c y) x₀ < -reweight A c y i) :
    x i = 1 := by
  rcases hbin with h0 | h1
  · exfalso
    have hle := boxSlack_le_of_isOpt A b F hF c y hx0 hx
    have hterm :
        max (reweight A c y i) 0 * x i + max (-reweight A c y i) 0 * (1 - x i) ≤
          boxSlack (reweight A c y) x :=
      Finset.single_le_sum
        (fun j _ => boxSlack_term_nonneg (reweight A c y j) (x j) (hbox j).1 (hbox j).2)
        (Finset.mem_univ i)
    have hge : -reweight A c y i ≤
        max (reweight A c y i) 0 * x i + max (-reweight A c y i) 0 * (1 - x i) := by
      rw [h0]
      have hm := le_max_left (-reweight A c y i) 0
      linarith only [hm]
    linarith only [hle, hterm, hge, hgap]
  · exact h1

/-- Residual disagreement cardinality bound on `[0, 1]`-bounded optima. -/
theorem box_residual_disagreement_bound [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (F : Set (n → ℝ))
    (hF : ∀ z ∈ F, A *ᵥ z = b) (c : n → ℝ) (y : m → ℝ)
    {x₀ x : n → ℝ} (hx0 : x₀ ∈ F) (hx : IsOpt F c x)
    (hbox : ∀ j, 0 ≤ x j ∧ x j ≤ 1)
    {τ : ℝ} (S : Finset n)
    (hS : ∀ i ∈ S,
      (τ ≤ reweight A c y i ∧ x i = 1) ∨ (τ ≤ -reweight A c y i ∧ x i = 0)) :
    (S.card : ℝ) * τ ≤ boxSlack (reweight A c y) x₀ := by
  have hle := boxSlack_le_of_isOpt A b F hF c y hx0 hx
  have hcard : (S.card : ℝ) * τ = ∑ _i ∈ S, τ := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have hsum1 :
      ∑ _i ∈ S, τ ≤
        ∑ i ∈ S, (max (reweight A c y i) 0 * x i + max (-reweight A c y i) 0 * (1 - x i)) := by
    refine Finset.sum_le_sum fun i hi => ?_
    rcases hS i hi with ⟨hτ, h1⟩ | ⟨hτ, h0⟩
    · rw [h1]
      have hm := le_max_left (reweight A c y i) 0
      linarith only [hτ, hm]
    · rw [h0]
      have hm := le_max_left (-reweight A c y i) 0
      linarith only [hτ, hm]
  have hsum2 :
      ∑ i ∈ S, (max (reweight A c y i) 0 * x i + max (-reweight A c y i) 0 * (1 - x i)) ≤
        boxSlack (reweight A c y) x :=
    Finset.sum_le_univ_sum_of_nonneg fun j =>
      boxSlack_term_nonneg (reweight A c y j) (x j) (hbox j).1 (hbox j).2
  exact hcard.trans_le (hsum1.trans (hsum2.trans hle))

end ExclusionAndResidualSupport

section SharpConverse

variable {m n : Type*}

/-- A shift `d` preserves all feasible gaps on `F`. -/
def PreservesGaps [Fintype n] (F : Set (n → ℝ)) (d : n → ℝ) : Prop :=
  ∀ c : n → ℝ, ∀ x₁ ∈ F, ∀ x₂ ∈ F,
    (c + d) ⬝ᵥ x₁ - (c + d) ⬝ᵥ x₂ = c ⬝ᵥ x₁ - c ⬝ᵥ x₂

/-- The set of differences between feasible vectors in `F`. -/
def feasibleDiffs (F : Set (n → ℝ)) : Set (n → ℝ) :=
  {v | ∃ x₁ ∈ F, ∃ x₂ ∈ F, v = x₁ - x₂}

/-- The real linear span of all feasible differences of `F`. -/
def diffSpan (F : Set (n → ℝ)) : Submodule ℝ (n → ℝ) :=
  Submodule.span ℝ (feasibleDiffs F)

theorem preservesGaps_iff_dot_diff [Fintype n] (F : Set (n → ℝ)) (d : n → ℝ) :
    PreservesGaps F d ↔ ∀ x₁ ∈ F, ∀ x₂ ∈ F, d ⬝ᵥ (x₁ - x₂) = 0 := by
  constructor
  · intro h x₁ hx₁ x₂ hx₂
    have h0 := h 0 x₁ hx₁ x₂ hx₂
    rw [zero_add, zero_dotProduct, zero_dotProduct, sub_self, ← dotProduct_sub] at h0
    exact h0
  · intro h c x₁ hx₁ x₂ hx₂
    have hd := h x₁ hx₁ x₂ hx₂
    rw [dotProduct_sub] at hd
    rw [add_dotProduct, add_dotProduct]
    linarith only [hd]

/-- A shift keeps all feasible gaps if and only if it is orthogonal to `diffSpan F`. -/
theorem preservesGaps_iff_orthogonal_diffSpan [Fintype n] (F : Set (n → ℝ)) (d : n → ℝ) :
    PreservesGaps F d ↔ ∀ v ∈ diffSpan F, d ⬝ᵥ v = 0 := by
  rw [preservesGaps_iff_dot_diff]
  constructor
  · intro h v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨x₁, hx₁, x₂, hx₂, rfl⟩
      exact h x₁ hx₁ x₂ hx₂
    · exact dotProduct_zero d
    · intro u w _ _ hu hw
      rw [dotProduct_add, hu, hw, add_zero]
    · intro a u _ hu
      rw [dotProduct_smul, hu, smul_zero]
  · intro h x₁ hx₁ x₂ hx₂
    exact h (x₁ - x₂) (Submodule.subset_span ⟨x₁, hx₁, x₂, hx₂, rfl⟩)

/-- Each feasible difference lies in the kernel of `A`. -/
theorem diffSpan_le_ker [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (F : Set (n → ℝ)) (hF : ∀ x ∈ F, A *ᵥ x = b) :
    diffSpan F ≤ LinearMap.ker A.mulVecLin := by
  rw [diffSpan, Submodule.span_le]
  rintro v ⟨x₁, hx₁, x₂, hx₂, rfl⟩
  show A *ᵥ (x₁ - x₂) = 0
  rw [Matrix.mulVec_sub, hF x₁ hx₁, hF x₂ hx₂, sub_self]

/-- Orthogonal decomposition of a finite real vector along a subspace. -/
private lemma exists_dot_decomp [Fintype n] (S : Submodule ℝ (n → ℝ)) (v : n → ℝ) :
    ∃ u ∈ S, ∃ w : n → ℝ, (∀ z ∈ S, z ⬝ᵥ w = 0) ∧ v = u + w := by
  let e : EuclideanSpace ℝ n ≃ₗ[ℝ] (n → ℝ) := WithLp.linearEquiv 2 ℝ (n → ℝ)
  let K : Submodule ℝ (EuclideanSpace ℝ n) := S.comap e.toLinearMap
  haveI : CompleteSpace K := FiniteDimensional.complete ℝ K
  obtain ⟨u', hu', w', hw', hvw⟩ := K.exists_add_mem_mem_orthogonal (e.symm v)
  refine ⟨e u', hu', e w', ?_, ?_⟩
  · intro z hz
    have hze : e.symm z ∈ K := by
      change e (e.symm z) ∈ S
      rw [e.apply_symm_apply]
      exact hz
    have hinner : ⟪e.symm z, w'⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal hze hw'
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hinner
    change e w' ⬝ᵥ WithLp.equiv 2 (n → ℝ) ((WithLp.equiv 2 (n → ℝ)).symm z) = 0 at hinner
    rw [Equiv.apply_symm_apply] at hinner
    rw [dotProduct_comm]
    exact hinner
  · calc
      v = e (e.symm v) := (e.apply_symm_apply v).symm
      _ = e (u' + w') := congrArg e hvw
      _ = e u' + e w' := map_add e u' w'

/-- A vector orthogonal to `ker A` lies in the row space `range (Aᵀ *ᵥ ·)`. -/
theorem exists_transpose_mulVec_of_ortho_ker [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (d : n → ℝ)
    (hortho : ∀ v : n → ℝ, A *ᵥ v = 0 → d ⬝ᵥ v = 0) :
    ∃ y : m → ℝ, d = Aᵀ *ᵥ y := by
  obtain ⟨u, hu, w, hw, hduw⟩ := exists_dot_decomp (LinearMap.range Aᵀ.mulVecLin) d
  rcases hu with ⟨y, hy⟩
  have hAw : A *ᵥ w = 0 := by
    have hdot : (A *ᵥ w) ⬝ᵥ (A *ᵥ w) = 0 := by
      rw [← dotProduct_transpose_mulVec]
      exact hw (Aᵀ *ᵥ (A *ᵥ w)) ⟨A *ᵥ w, rfl⟩
    exact dotProduct_self_eq_zero.mp hdot
  have hdw : d ⬝ᵥ w = 0 := hortho w hAw
  have huw : u ⬝ᵥ w = 0 := hw u ⟨y, hy⟩
  have hww : w ⬝ᵥ w = 0 := by
    have hsum : (u + w) ⬝ᵥ w = 0 := by rwa [← hduw]
    rw [add_dotProduct, huw, zero_add] at hsum
    exact hsum
  have hw0 : w = 0 := dotProduct_self_eq_zero.mp hww
  refine ⟨y, ?_⟩
  rw [hduw, hw0, add_zero]
  exact hy.symm

/-- If the feasible differences span `ker A`, each shift that keeps all gaps has the form `Aᵀ *ᵥ y`. -/
theorem preservesGaps_iff_exists_transpose_mulVec [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (F : Set (n → ℝ))
    (hF : ∀ x ∈ F, A *ᵥ x = b)
    (hspan : LinearMap.ker A.mulVecLin ≤ diffSpan F)
    (d : n → ℝ) :
    PreservesGaps F d ↔ ∃ y : m → ℝ, d = Aᵀ *ᵥ y := by
  constructor
  · intro hpres
    have hortho := (preservesGaps_iff_orthogonal_diffSpan F d).mp hpres
    refine exists_transpose_mulVec_of_ortho_ker A d fun v hv => ?_
    exact hortho v (hspan hv)
  · rintro ⟨y, rfl⟩ c x₁ hx₁ x₂ hx₂
    exact gap_reweight A b F hF c y hx₁ hx₂

/-- The converse holds for all shifts if and only if `diffSpan F` contains `ker A`. -/
theorem converse_holds_iff_ker_le_diffSpan [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (F : Set (n → ℝ))
    (hF : ∀ x ∈ F, A *ᵥ x = b) :
    (∀ d : n → ℝ, PreservesGaps F d → ∃ y : m → ℝ, d = Aᵀ *ᵥ y) ↔
      LinearMap.ker A.mulVecLin ≤ diffSpan F := by
  constructor
  · intro hconv v hv
    obtain ⟨u, hu, w, hw, hvuw⟩ := exists_dot_decomp (diffSpan F) v
    have hpres : PreservesGaps F w := by
      rw [preservesGaps_iff_orthogonal_diffSpan]
      intro z hz
      rw [dotProduct_comm]
      exact hw z hz
    obtain ⟨y, hy⟩ := hconv w hpres
    have hAu : A *ᵥ u = 0 := diffSpan_le_ker A b F hF hu
    have hAw : A *ᵥ w = 0 := by
      have h1 : A *ᵥ (u + w) = 0 := by
        rw [← hvuw]
        exact hv
      rw [Matrix.mulVec_add, hAu, zero_add] at h1
      exact h1
    have hww : w ⬝ᵥ w = 0 := by
      calc
        w ⬝ᵥ w = (Aᵀ *ᵥ y) ⬝ᵥ w := congrArg (fun z => z ⬝ᵥ w) hy
        _ = y ⬝ᵥ (A *ᵥ w) := dotProduct_transpose_mulVec A y w
        _ = y ⬝ᵥ 0 := congrArg (fun z => y ⬝ᵥ z) hAw
        _ = 0 := dotProduct_zero y
    have hw0 : w = 0 := dotProduct_self_eq_zero.mp hww
    rw [hvuw, hw0, add_zero]
    exact hu
  · intro hspan d hpres
    exact (preservesGaps_iff_exists_transpose_mulVec A b F hF hspan d).mp hpres

end SharpConverse

namespace NaiveConverseCounterexample

/-- Constraint matrix for the binary system `x 0 + x 1 + 2 * x 2 = 1`. -/
def A : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of ![![1, 1, 2]]

/-- Right-hand side of the counterexample constraint. -/
def b : Fin 1 → ℝ := ![1]

/-- Binary feasible set for `A *ᵥ x = b`. -/
def F : Set (Fin 3 → ℝ) :=
  {x | A *ᵥ x = b ∧ ∀ j, x j = 0 ∨ x j = 1}

def x₁ : Fin 3 → ℝ := ![1, 0, 0]
def x₂ : Fin 3 → ℝ := ![0, 1, 0]
def d : Fin 3 → ℝ := ![0, 0, 1]

theorem x₁_mem : x₁ ∈ F := by
  refine ⟨?_, ?_⟩
  · funext i
    fin_cases i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    change (1 : ℝ) * 1 + 1 * 0 + 2 * 0 = 1
    norm_num
  · intro j
    fin_cases j
    · right; rfl
    · left; rfl
    · left; rfl

theorem x₂_mem : x₂ ∈ F := by
  refine ⟨?_, ?_⟩
  · funext i
    fin_cases i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    change (1 : ℝ) * 0 + 1 * 1 + 2 * 0 = 1
    norm_num
  · intro j
    fin_cases j
    · left; rfl
    · right; rfl
    · left; rfl

theorem x₁_ne_x₂ : x₁ ≠ x₂ := by
  intro h
  have h0 : (1 : ℝ) = 0 := congrFun h 0
  norm_num at h0

theorem coord_two_eq_zero {x : Fin 3 → ℝ} (hx : x ∈ F) : x 2 = 0 := by
  have h0 : (A *ᵥ x) 0 = b 0 := congrFun hx.1 0
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0
  change (1 : ℝ) * x 0 + 1 * x 1 + 2 * x 2 = 1 at h0
  have hx0_nn : 0 ≤ x 0 := by rcases hx.2 0 with h | h <;> linarith only [h]
  have hx1_nn : 0 ≤ x 1 := by rcases hx.2 1 with h | h <;> linarith only [h]
  rcases hx.2 2 with h20 | h21
  · exact h20
  · linarith only [h0, hx0_nn, hx1_nn, h21]

theorem d_preservesGaps : PreservesGaps F d := by
  rw [preservesGaps_iff_dot_diff]
  intro x hx y hy
  rw [dotProduct, Fin.sum_univ_three]
  change (0 : ℝ) * (x 0 - y 0) + 0 * (x 1 - y 1) + 1 * (x 2 - y 2) = 0
  rw [coord_two_eq_zero hx, coord_two_eq_zero hy]
  ring

theorem d_not_rowSpace : ∀ y : Fin 1 → ℝ, d ≠ Aᵀ *ᵥ y := by
  intro y hy
  have h0 : d 0 = (Aᵀ *ᵥ y) 0 := congrFun hy 0
  have h2 : d 2 = (Aᵀ *ᵥ y) 2 := congrFun hy 2
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one] at h0 h2
  change (0 : ℝ) = 1 * y 0 at h0
  change (1 : ℝ) = 2 * y 0 at h2
  linarith only [h0, h2]

/-- Binary constraints can imply an equality that the rows of `A` do not span. -/
theorem naive_converse_false :
    (∀ x ∈ F, A *ᵥ x = b) ∧ x₁ ∈ F ∧ x₂ ∈ F ∧ x₁ ≠ x₂ ∧
      PreservesGaps F d ∧ ∀ y : Fin 1 → ℝ, d ≠ Aᵀ *ᵥ y :=
  ⟨fun _ hx => hx.1, x₁_mem, x₂_mem, x₁_ne_x₂, d_preservesGaps, d_not_rowSpace⟩

end NaiveConverseCounterexample

section PrescribedDegreeSubgraphs

variable {V E : Type*}

/-- Vertex-edge incidence matrix of a graph with endpoint maps `u` and `v`. -/
def incidenceMatrix [DecidableEq V] (u v : E → V) : Matrix V E ℝ :=
  fun w e => (if w = u e then 1 else 0) + (if w = v e then 1 else 0)

/-- Indicator vector of an edge subset `S`. -/
def edgeIndicator [DecidableEq E] (S : Finset E) : E → ℝ :=
  fun e => if e ∈ S then 1 else 0

/-- Degree of vertex `w` in the subgraph with edge set `S`. -/
def subgraphDeg [DecidableEq V] (u v : E → V) (S : Finset E) (w : V) : ℕ :=
  (S.filter (fun e => w = u e)).card + (S.filter (fun e => w = v e)).card

/-- Total edge cost of a subgraph `S`. -/
def subgraphCost (c : E → ℝ) (S : Finset E) : ℝ :=
  ∑ e ∈ S, c e

/-- Indicator vectors of subgraphs with fixed vertex degrees `d`. -/
def prescribedDegreeSet [DecidableEq V] [DecidableEq E]
    (u v : E → V) (d : V → ℕ) : Set (E → ℝ) :=
  {x | ∃ S : Finset E, x = edgeIndicator S ∧ ∀ w : V, subgraphDeg u v S w = d w}

/-- Optimality of a subgraph `S` among all subgraphs with degree vector `d`. -/
def IsOptSubgraph [DecidableEq V] (u v : E → V) (d : V → ℕ)
    (c : E → ℝ) (S : Finset E) : Prop :=
  (∀ w, subgraphDeg u v S w = d w) ∧
    ∀ S' : Finset E, (∀ w, subgraphDeg u v S' w = d w) →
      subgraphCost c S ≤ subgraphCost c S'

private lemma edgeIndicator_box [DecidableEq E] (S : Finset E) (e : E) :
    0 ≤ edgeIndicator S e ∧ edgeIndicator S e ≤ 1 := by
  unfold edgeIndicator
  split_ifs <;> norm_num

private lemma edgeIndicator_binary [DecidableEq E] (S : Finset E) (e : E) :
    edgeIndicator S e = 0 ∨ edgeIndicator S e = 1 := by
  unfold edgeIndicator
  split_ifs
  · right; rfl
  · left; rfl

theorem dotProduct_edgeIndicator [Fintype E] [DecidableEq E]
    (c : E → ℝ) (S : Finset E) :
    c ⬝ᵥ edgeIndicator S = subgraphCost c S := by
  unfold dotProduct edgeIndicator subgraphCost
  have hterm : ∀ e : E, c e * (if e ∈ S then (1 : ℝ) else 0) = if e ∈ S then c e else 0 := by
    intro e
    split_ifs <;> ring
  simp_rw [hterm]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

theorem incidenceMatrix_mulVec_edgeIndicator [Fintype E] [DecidableEq V] [DecidableEq E]
    (u v : E → V) (S : Finset E) (w : V) :
    (incidenceMatrix u v *ᵥ edgeIndicator S) w = (subgraphDeg u v S w : ℝ) := by
  have h1 : (incidenceMatrix u v *ᵥ edgeIndicator S) w =
      ∑ e ∈ S, incidenceMatrix u v w e :=
    dotProduct_edgeIndicator (incidenceMatrix u v w) S
  rw [h1]
  unfold incidenceMatrix subgraphDeg
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole, Nat.cast_add]

theorem reweight_incidenceMatrix [Fintype V] [DecidableEq V]
    (u v : E → V) (c : E → ℝ) (y : V → ℝ) (e : E) :
    reweight (incidenceMatrix u v) c y e = c e + y (u e) + y (v e) := by
  unfold reweight
  change c e + ∑ w : V, incidenceMatrix u v w e * y w = c e + y (u e) + y (v e)
  have hterm : ∀ w : V, incidenceMatrix u v w e * y w =
      (if w = u e then y w else 0) + (if w = v e then y w else 0) := by
    intro w
    unfold incidenceMatrix
    split_ifs <;> ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    if_pos (Finset.mem_univ (u e)), if_pos (Finset.mem_univ (v e))]
  ring

theorem prescribedDegreeSet_eq [Fintype E] [DecidableEq V] [DecidableEq E]
    (u v : E → V) (d : V → ℕ) {x : E → ℝ} (hx : x ∈ prescribedDegreeSet u v d) :
    incidenceMatrix u v *ᵥ x = fun w => (d w : ℝ) := by
  rcases hx with ⟨S, rfl, hdeg⟩
  funext w
  rw [incidenceMatrix_mulVec_edgeIndicator, hdeg w]

theorem isOptSubgraph_iff_isOpt [Fintype E] [DecidableEq V] [DecidableEq E]
    (u v : E → V) (d : V → ℕ) (c : E → ℝ) (S : Finset E) :
    IsOptSubgraph u v d c S ↔ IsOpt (prescribedDegreeSet u v d) c (edgeIndicator S) := by
  constructor
  · rintro ⟨hdeg, hmin⟩
    refine ⟨⟨S, rfl, hdeg⟩, ?_⟩
    rintro _ ⟨S', rfl, hdeg'⟩
    rw [dotProduct_edgeIndicator, dotProduct_edgeIndicator]
    exact hmin S' hdeg'
  · rintro ⟨⟨S₀, hS₀, hdeg₀⟩, hmin⟩
    have hSeq : S = S₀ := by
      ext e
      have he := congrFun hS₀ e
      by_cases h1 : e ∈ S <;> by_cases h2 : e ∈ S₀
      · exact ⟨fun _ => h2, fun _ => h1⟩
      · simp only [edgeIndicator, if_pos h1, if_neg h2] at he
        norm_num at he
      · simp only [edgeIndicator, if_neg h1, if_pos h2] at he
        norm_num at he
      · exact ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩
    subst hSeq
    refine ⟨hdeg₀, fun S' hdeg' => ?_⟩
    have hle := hmin (edgeIndicator S') ⟨S', rfl, hdeg'⟩
    rwa [dotProduct_edgeIndicator, dotProduct_edgeIndicator] at hle

/-- Vertex potentials preserve all cost gaps between subgraphs with equal degrees. -/
theorem prescribedDegree_gap_reweight [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (u v : E → V) (d : V → ℕ) (c : E → ℝ) (y : V → ℝ)
    {S₁ S₂ : Finset E}
    (h₁ : ∀ w, subgraphDeg u v S₁ w = d w)
    (h₂ : ∀ w, subgraphDeg u v S₂ w = d w) :
    subgraphCost (fun e => c e + y (u e) + y (v e)) S₁ -
        subgraphCost (fun e => c e + y (u e) + y (v e)) S₂ =
      subgraphCost c S₁ - subgraphCost c S₂ := by
  have hrew : (fun e => c e + y (u e) + y (v e)) = reweight (incidenceMatrix u v) c y :=
    funext fun e => (reweight_incidenceMatrix u v c y e).symm
  rw [hrew, ← dotProduct_edgeIndicator, ← dotProduct_edgeIndicator,
    ← dotProduct_edgeIndicator, ← dotProduct_edgeIndicator]
  exact gap_reweight (incidenceMatrix u v) (fun w => (d w : ℝ)) (prescribedDegreeSet u v d)
    (fun _ hx => prescribedDegreeSet_eq u v d hx) c y ⟨S₁, rfl, h₁⟩ ⟨S₂, rfl, h₂⟩

/-- Replace two edges `e₁`, `e₂` in `S` with two edges `f₁`, `f₂`. -/
def swapEdges [DecidableEq E] (S : Finset E) (e₁ e₂ f₁ f₂ : E) : Finset E :=
  insert f₁ (insert f₂ ((S.erase e₁).erase e₂))

theorem edgeIndicator_swapEdges [DecidableEq E] (S : Finset E) {e₁ e₂ f₁ f₂ : E}
    (he₁ : e₁ ∈ S) (he₂ : e₂ ∈ S) (he : e₁ ≠ e₂)
    (hf₁ : f₁ ∉ S) (hf₂ : f₂ ∉ S) (hf : f₁ ≠ f₂) :
    edgeIndicator (swapEdges S e₁ e₂ f₁ f₂) =
      edgeIndicator S - Pi.single e₁ 1 - Pi.single e₂ 1 + Pi.single f₁ 1 + Pi.single f₂ 1 := by
  funext e
  have he₁f₁ : e₁ ≠ f₁ := fun h => hf₁ (h ▸ he₁)
  have he₁f₂ : e₁ ≠ f₂ := fun h => hf₂ (h ▸ he₁)
  have he₂f₁ : e₂ ≠ f₁ := fun h => hf₁ (h ▸ he₂)
  have he₂f₂ : e₂ ≠ f₂ := fun h => hf₂ (h ▸ he₂)
  simp only [edgeIndicator, swapEdges, Pi.add_apply, Pi.sub_apply, Pi.single_apply,
    Finset.mem_insert, Finset.mem_erase]
  by_cases h1 : e = f₁
  · subst h1
    simp [hf₁, hf, he₁f₁.symm, he₂f₁.symm]
  · by_cases h2 : e = f₂
    · subst h2
      simp [hf₂, h1, he₁f₂.symm, he₂f₂.symm]
    · by_cases h3 : e = e₁
      · subst h3
        simp [he₁, h1, h2, he]
      · by_cases h4 : e = e₂
        · subst h4
          simp [he₂, h1, h2, h3]
        · by_cases hS : e ∈ S <;> simp [h1, h2, h3, h4, hS]

/-- A balanced two-edge swap keeps each vertex degree unchanged. -/
theorem subgraphDeg_swapEdges [Fintype E] [DecidableEq V] [DecidableEq E]
    (u v : E → V) (S : Finset E) {e₁ e₂ f₁ f₂ : E}
    (he₁ : e₁ ∈ S) (he₂ : e₂ ∈ S) (he : e₁ ≠ e₂)
    (hf₁ : f₁ ∉ S) (hf₂ : f₂ ∉ S) (hf : f₁ ≠ f₂)
    (hu₁ : u e₁ = u f₁) (hv₁ : v e₁ = u f₂)
    (hu₂ : u e₂ = v f₁) (hv₂ : v e₂ = v f₂) (w : V) :
    subgraphDeg u v (swapEdges S e₁ e₂ f₁ f₂) w = subgraphDeg u v S w := by
  apply Nat.cast_injective (R := ℝ)
  rw [← incidenceMatrix_mulVec_edgeIndicator, ← incidenceMatrix_mulVec_edgeIndicator,
    edgeIndicator_swapEdges S he₁ he₂ he hf₁ hf₂ hf]
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_single_one,
    Pi.add_apply, Pi.sub_apply, Matrix.transpose_apply]
  have hbal :
      incidenceMatrix u v w f₁ + incidenceMatrix u v w f₂ =
        incidenceMatrix u v w e₁ + incidenceMatrix u v w e₂ := by
    unfold incidenceMatrix
    rw [hu₁, hv₁, hu₂, hv₂]
    ring
  linarith only [hbal]

/-- A two-edge improvement for shifted costs excludes the subgraph `S`. -/
theorem prescribedDegree_swap_not_opt [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (u v : E → V) (d : V → ℕ) (c : E → ℝ) (y : V → ℝ)
    {S : Finset E} {e₁ e₂ f₁ f₂ : E}
    (he₁ : e₁ ∈ S) (he₂ : e₂ ∈ S) (he : e₁ ≠ e₂)
    (hf₁ : f₁ ∉ S) (hf₂ : f₂ ∉ S) (hf : f₁ ≠ f₂)
    (hu₁ : u e₁ = u f₁) (hv₁ : v e₁ = u f₂)
    (hu₂ : u e₂ = v f₁) (hv₂ : v e₂ = v f₂)
    (hgain : (c f₁ + y (u f₁) + y (v f₁)) + (c f₂ + y (u f₂) + y (v f₂)) <
      (c e₁ + y (u e₁) + y (v e₁)) + (c e₂ + y (u e₂) + y (v e₂))) :
    ¬ IsOptSubgraph u v d c S := by
  intro hopt
  have hopt' : IsOpt (prescribedDegreeSet u v d) c (edgeIndicator S) :=
    (isOptSubgraph_iff_isOpt u v d c S).mp hopt
  refine exclude_of_exchange (incidenceMatrix u v) (fun w => (d w : ℝ))
    (prescribedDegreeSet u v d) (fun _ hx => prescribedDegreeSet_eq u v d hx)
    c y (fun x => x = edgeIndicator S) ?_ hopt' rfl
  rintro _ _ rfl
  refine ⟨edgeIndicator (swapEdges S e₁ e₂ f₁ f₂), ?_, ?_⟩
  · refine ⟨swapEdges S e₁ e₂ f₁ f₂, rfl, fun w => ?_⟩
    rw [subgraphDeg_swapEdges u v S he₁ he₂ he hf₁ hf₂ hf hu₁ hv₁ hu₂ hv₂ w]
    exact hopt.1 w
  · rw [edgeIndicator_swapEdges S he₁ he₂ he hf₁ hf₂ hf]
    have hdiff :
        edgeIndicator S - Pi.single e₁ 1 - Pi.single e₂ 1 + Pi.single f₁ 1 + Pi.single f₂ 1 -
            edgeIndicator S =
          Pi.single f₁ 1 + Pi.single f₂ 1 - Pi.single e₁ 1 - Pi.single e₂ 1 := by
      funext e
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    rw [hdiff]
    simp only [dotProduct_add, dotProduct_sub, dotProduct_single_one, reweight_incidenceMatrix]
    linarith only [hgain]

/-- Zero box slack for a vertex potential certifies optimality of `S₀`. -/
theorem prescribedDegree_opt_of_zero_boxSlack [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (u v : E → V) (d : V → ℕ) (c : E → ℝ) (y : V → ℝ)
    {S₀ : Finset E} (hS₀ : ∀ w, subgraphDeg u v S₀ w = d w)
    (hzero : boxSlack (reweight (incidenceMatrix u v) c y) (edgeIndicator S₀) = 0) :
    IsOptSubgraph u v d c S₀ := by
  rw [isOptSubgraph_iff_isOpt]
  refine isOpt_of_zero_boxSlack (incidenceMatrix u v) (fun w => (d w : ℝ))
    (prescribedDegreeSet u v d) (fun _ hx => prescribedDegreeSet_eq u v d hx)
    ?_ c y ⟨S₀, rfl, hS₀⟩ hzero
  rintro _ ⟨S', rfl, _⟩ e
  exact edgeIndicator_box S' e

/-- An edge exclusion certificate for a fixed degree vector. -/
theorem prescribedDegree_exclude_of_boxSlack [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (u v : E → V) (d : V → ℕ) (c : E → ℝ) (y : V → ℝ)
    {S₀ S : Finset E} (hS₀ : ∀ w, subgraphDeg u v S₀ w = d w)
    (hS : IsOptSubgraph u v d c S) {e : E}
    (hgap : boxSlack (reweight (incidenceMatrix u v) c y) (edgeIndicator S₀) <
      c e + y (u e) + y (v e)) :
    e ∉ S := by
  have hzero : edgeIndicator S e = 0 := by
    refine exclude_binary_of_boxSlack (incidenceMatrix u v) (fun w => (d w : ℝ))
      (prescribedDegreeSet u v d) (fun _ hx => prescribedDegreeSet_eq u v d hx)
      c y ⟨S₀, rfl, hS₀⟩ ((isOptSubgraph_iff_isOpt u v d c S).mp hS)
      (fun j => edgeIndicator_box S j) (edgeIndicator_binary S e) ?_
    rwa [reweight_incidenceMatrix]
  intro he
  simp only [edgeIndicator, if_pos he] at hzero
  norm_num at hzero

/-- A certificate for a mandatory edge at a fixed degree vector. -/
theorem prescribedDegree_fix_of_boxSlack [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (u v : E → V) (d : V → ℕ) (c : E → ℝ) (y : V → ℝ)
    {S₀ S : Finset E} (hS₀ : ∀ w, subgraphDeg u v S₀ w = d w)
    (hS : IsOptSubgraph u v d c S) {e : E}
    (hgap : boxSlack (reweight (incidenceMatrix u v) c y) (edgeIndicator S₀) <
      -(c e + y (u e) + y (v e))) :
    e ∈ S := by
  have hone : edgeIndicator S e = 1 := by
    refine fix_binary_of_boxSlack (incidenceMatrix u v) (fun w => (d w : ℝ))
      (prescribedDegreeSet u v d) (fun _ hx => prescribedDegreeSet_eq u v d hx)
      c y ⟨S₀, rfl, hS₀⟩ ((isOptSubgraph_iff_isOpt u v d c S).mp hS)
      (fun j => edgeIndicator_box S j) (edgeIndicator_binary S e) ?_
    rwa [reweight_incidenceMatrix]
  by_contra he
  simp only [edgeIndicator, if_neg he] at hone
  norm_num at hone

/-- Residual support bound for optimal subgraphs with fixed degrees and nonnegative shifted edge costs. -/
theorem prescribedDegree_residual_support_bound [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (u v : E → V) (d : V → ℕ) (c : E → ℝ) (y : V → ℝ)
    (hr : ∀ e, 0 ≤ c e + y (u e) + y (v e))
    {S₀ S : Finset E} (hS₀ : ∀ w, subgraphDeg u v S₀ w = d w)
    (hS : IsOptSubgraph u v d c S)
    {τ : ℝ} (T : Finset E) (hTS : T ⊆ S)
    (hT : ∀ e ∈ T, τ ≤ c e + y (u e) + y (v e)) :
    (T.card : ℝ) * τ ≤ subgraphCost (fun e => c e + y (u e) + y (v e)) S₀ := by
  have hrew : ∀ e, reweight (incidenceMatrix u v) c y e = c e + y (u e) + y (v e) :=
    reweight_incidenceMatrix u v c y
  have hbound := residual_support_card_bound (incidenceMatrix u v) (fun w => (d w : ℝ))
    (prescribedDegreeSet u v d) (fun _ hx => prescribedDegreeSet_eq u v d hx)
    c y (fun e => by rw [hrew e]; exact hr e)
    ⟨S₀, rfl, hS₀⟩ ((isOptSubgraph_iff_isOpt u v d c S).mp hS)
    (fun e => (edgeIndicator_box S e).1)
    (by norm_num : (0 : ℝ) ≤ 1) T
    (fun e he => by
      refine ⟨?_, ?_⟩
      · rw [hrew e]; exact hT e he
      · simp only [edgeIndicator, if_pos (hTS he), le_refl])
  have hcost :
      reweight (incidenceMatrix u v) c y ⬝ᵥ edgeIndicator S₀ =
        subgraphCost (fun e => c e + y (u e) + y (v e)) S₀ := by
    rw [dotProduct_edgeIndicator]
    exact Finset.sum_congr rfl fun e _ => hrew e
  rw [mul_one, hcost] at hbound
  exact hbound

/-- Signed residual disagreement bound for optimal subgraphs with fixed degrees. -/
theorem prescribedDegree_disagreement_bound [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (u v : E → V) (d : V → ℕ) (c : E → ℝ) (y : V → ℝ)
    {S₀ S : Finset E} (hS₀ : ∀ w, subgraphDeg u v S₀ w = d w)
    (hS : IsOptSubgraph u v d c S)
    {τ : ℝ} (T : Finset E)
    (hT : ∀ e ∈ T,
      (τ ≤ c e + y (u e) + y (v e) ∧ e ∈ S) ∨
      (τ ≤ -(c e + y (u e) + y (v e)) ∧ e ∉ S)) :
    (T.card : ℝ) * τ ≤
      boxSlack (reweight (incidenceMatrix u v) c y) (edgeIndicator S₀) := by
  refine box_residual_disagreement_bound (incidenceMatrix u v) (fun w => (d w : ℝ))
    (prescribedDegreeSet u v d) (fun _ hx => prescribedDegreeSet_eq u v d hx)
    c y ⟨S₀, rfl, hS₀⟩ ((isOptSubgraph_iff_isOpt u v d c S).mp hS)
    (fun e => edgeIndicator_box S e) T fun e he => ?_
  rw [reweight_incidenceMatrix]
  rcases hT e he with ⟨hτ, hmem⟩ | ⟨hτ, hmem⟩
  · left
    exact ⟨hτ, by simp only [edgeIndicator, if_pos hmem]⟩
  · right
    exact ⟨hτ, by simp only [edgeIndicator, if_neg hmem]⟩

end PrescribedDegreeSubgraphs

namespace K4MatchingExample

/-- Complete graph `K_4` with edges `(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)`. -/
def u : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]
def v : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]

/-- Degree vector for perfect matchings on `K_4`. -/
def d : Fin 4 → ℕ := ![1, 1, 1, 1]

/-- Edge `4 = (1, 3)` has the unique minimum cost of `2`. -/
def c : Fin 6 → ℝ := ![5, 13, 8, 7, 2, 5]

/-- Vertex potential that certifies the optimal matching `M₀ = {0, 5}`. -/
def y : Fin 4 → ℝ := ![-6, 0, -6, 0]

/-- Candidate perfect matching `{(0, 1), (2, 3)}`. -/
def M₀ : Finset (Fin 6) := {0, 5}

theorem M₀_deg : ∀ w : Fin 4, subgraphDeg u v M₀ w = d w := by
  decide

theorem edge4_strictly_cheapest : ∀ e : Fin 6, e ≠ 4 → c 4 < c e := by
  intro e he
  fin_cases e
  · change (2 : ℝ) < 5; norm_num
  · change (2 : ℝ) < 13; norm_num
  · change (2 : ℝ) < 8; norm_num
  · change (2 : ℝ) < 7; norm_num
  · exact (he rfl).elim
  · change (2 : ℝ) < 5; norm_num

theorem boxSlack_M₀_eq_zero :
    boxSlack (reweight (incidenceMatrix u v) c y) (edgeIndicator M₀) = 0 := by
  unfold boxSlack
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [reweight_incidenceMatrix]
  fin_cases e
  · change
      max (5 + (-6 : ℝ) + 0) 0 * (if (0 : Fin 6) ∈ ({0, 5} : Finset (Fin 6)) then 1 else 0) +
        max (-(5 + (-6) + 0)) 0 *
          (1 - if (0 : Fin 6) ∈ ({0, 5} : Finset (Fin 6)) then 1 else 0) = 0
    rw [if_pos (by decide : (0 : Fin 6) ∈ ({0, 5} : Finset (Fin 6)))]
    rw [max_eq_right (by norm_num : (5 + (-6 : ℝ) + 0) ≤ 0)]
    ring
  · change
      max (13 + (-6 : ℝ) + (-6)) 0 * (if (1 : Fin 6) ∈ ({0, 5} : Finset (Fin 6)) then 1 else 0) +
        max (-(13 + (-6) + (-6))) 0 *
          (1 - if (1 : Fin 6) ∈ ({0, 5} : Finset (Fin 6)) then 1 else 0) = 0
    rw [if_neg (by decide : (1 : Fin 6) ∉ ({0, 5} : Finset (Fin 6)))]
    rw [max_eq_right (by norm_num : -(13 + (-6 : ℝ) + (-6)) ≤ 0)]
    ring
  · change
      max (8 + (-6 : ℝ) + 0) 0 * (if (2 : Fin 6) ∈ ({0, 5} : Finset (Fin 6)) then 1 else 0) +
        max (-(8 + (-6) + 0)) 0 *
          (1 - if (2 : Fin 6) ∈ ({0, 5} : Finset (Fin 6)) then 1 else 0) = 0
    rw [if_neg (by decide : (2 : Fin 6) ∉ ({0, 5} : Finset (Fin 6)))]
    rw [max_eq_right (by norm_num : -(8 + (-6 : ℝ) + 0) ≤ 0)]
    ring
  · change
      max (7 + (0 : ℝ) + (-6)) 0 * (if (3 : Fin 6) ∈ ({0, 5} : Finset (Fin 6)) then 1 else 0) +
        max (-(7 + 0 + (-6))) 0 *
          (1 - if (3 : Fin 6) ∈ ({0, 5} : Finset (Fin 6)) then 1 else 0) = 0
    rw [if_neg (by decide : (3 : Fin 6) ∉ ({0, 5} : Finset (Fin 6)))]
    rw [max_eq_right (by norm_num : -(7 + (0 : ℝ) + (-6)) ≤ 0)]
    ring
  · change
      max (2 + (0 : ℝ) + 0) 0 * (if (4 : Fin 6) ∈ ({0, 5} : Finset (Fin 6)) then 1 else 0) +
        max (-(2 + 0 + 0)) 0 *
          (1 - if (4 : Fin 6) ∈ ({0, 5} : Finset (Fin 6)) then 1 else 0) = 0
    rw [if_neg (by decide : (4 : Fin 6) ∉ ({0, 5} : Finset (Fin 6)))]
    rw [max_eq_right (by norm_num : -(2 + (0 : ℝ) + 0) ≤ 0)]
    ring
  · change
      max (5 + (-6 : ℝ) + 0) 0 * (if (5 : Fin 6) ∈ ({0, 5} : Finset (Fin 6)) then 1 else 0) +
        max (-(5 + (-6) + 0)) 0 *
          (1 - if (5 : Fin 6) ∈ ({0, 5} : Finset (Fin 6)) then 1 else 0) = 0
    rw [if_pos (by decide : (5 : Fin 6) ∈ ({0, 5} : Finset (Fin 6)))]
    rw [max_eq_right (by norm_num : (5 + (-6 : ℝ) + 0) ≤ 0)]
    ring

theorem M₀_isOpt : IsOptSubgraph u v d c M₀ :=
  prescribedDegree_opt_of_zero_boxSlack u v d c y M₀_deg boxSlack_M₀_eq_zero

theorem edge0_fixed {S : Finset (Fin 6)} (hS : IsOptSubgraph u v d c S) :
    (0 : Fin 6) ∈ S := by
  refine prescribedDegree_fix_of_boxSlack u v d c y M₀_deg hS ?_
  rw [boxSlack_M₀_eq_zero]
  change (0 : ℝ) < -(5 + (-6) + 0)
  norm_num

theorem edge1_excluded {S : Finset (Fin 6)} (hS : IsOptSubgraph u v d c S) :
    (1 : Fin 6) ∉ S := by
  refine prescribedDegree_exclude_of_boxSlack u v d c y M₀_deg hS ?_
  rw [boxSlack_M₀_eq_zero]
  change (0 : ℝ) < 13 + (-6) + (-6)
  norm_num

theorem edge2_excluded {S : Finset (Fin 6)} (hS : IsOptSubgraph u v d c S) :
    (2 : Fin 6) ∉ S := by
  refine prescribedDegree_exclude_of_boxSlack u v d c y M₀_deg hS ?_
  rw [boxSlack_M₀_eq_zero]
  change (0 : ℝ) < 8 + (-6) + 0
  norm_num

theorem edge3_excluded {S : Finset (Fin 6)} (hS : IsOptSubgraph u v d c S) :
    (3 : Fin 6) ∉ S := by
  refine prescribedDegree_exclude_of_boxSlack u v d c y M₀_deg hS ?_
  rw [boxSlack_M₀_eq_zero]
  change (0 : ℝ) < 7 + 0 + (-6)
  norm_num

/-- Edge `4 = (1, 3)` has the lowest initial cost. No optimal perfect matching contains this edge. -/
theorem edge4_excluded {S : Finset (Fin 6)} (hS : IsOptSubgraph u v d c S) :
    (4 : Fin 6) ∉ S := by
  refine prescribedDegree_exclude_of_boxSlack u v d c y M₀_deg hS ?_
  rw [boxSlack_M₀_eq_zero]
  change (0 : ℝ) < 2 + 0 + 0
  norm_num

theorem edge5_fixed {S : Finset (Fin 6)} (hS : IsOptSubgraph u v d c S) :
    (5 : Fin 6) ∈ S := by
  refine prescribedDegree_fix_of_boxSlack u v d c y M₀_deg hS ?_
  rw [boxSlack_M₀_eq_zero]
  change (0 : ℝ) < -(5 + (-6) + 0)
  norm_num

/-- The potential certificate fixes `M₀` as the unique optimal perfect matching. -/
theorem unique_opt {S : Finset (Fin 6)} (hS : IsOptSubgraph u v d c S) : S = M₀ := by
  ext e
  fin_cases e
  · exact ⟨fun _ => by decide, fun _ => edge0_fixed hS⟩
  · exact ⟨fun h => (edge1_excluded hS h).elim, fun h => absurd h (by decide)⟩
  · exact ⟨fun h => (edge2_excluded hS h).elim, fun h => absurd h (by decide)⟩
  · exact ⟨fun h => (edge3_excluded hS h).elim, fun h => absurd h (by decide)⟩
  · exact ⟨fun h => (edge4_excluded hS h).elim, fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => by decide, fun _ => edge5_fixed hS⟩

end K4MatchingExample

#print axioms obj_reweight
#print axioms gap_reweight
#print axioms isOpt_reweight_iff
#print axioms exclude_of_exchange
#print axioms exclude_coord_of_exchange
#print axioms fix_coord_of_exchange
#print axioms isOpt_of_zero_residual
#print axioms residual_support_card_bound
#print axioms support_subset_zero_residual
#print axioms exclude_coord_of_residual_gap
#print axioms isOpt_of_zero_boxSlack
#print axioms exclude_binary_of_boxSlack
#print axioms fix_binary_of_boxSlack
#print axioms box_residual_disagreement_bound
#print axioms preservesGaps_iff_orthogonal_diffSpan
#print axioms preservesGaps_iff_exists_transpose_mulVec
#print axioms converse_holds_iff_ker_le_diffSpan
#print axioms NaiveConverseCounterexample.naive_converse_false
#print axioms prescribedDegree_gap_reweight
#print axioms subgraphDeg_swapEdges
#print axioms prescribedDegree_swap_not_opt
#print axioms prescribedDegree_opt_of_zero_boxSlack
#print axioms prescribedDegree_exclude_of_boxSlack
#print axioms prescribedDegree_fix_of_boxSlack
#print axioms prescribedDegree_residual_support_bound
#print axioms prescribedDegree_disagreement_bound
#print axioms K4MatchingExample.edge4_excluded
#print axioms K4MatchingExample.unique_opt

end EqualityOrbit
