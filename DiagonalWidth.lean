import Mathlib.Analysis.Convex.Basic
import SpectralWidthMinimax

open scoped BigOperators
namespace DiagonalWidth

/-- Index type for the four-coordinate counterexample. -/
abbrev V := Fin 4

/-- Sum of squared entries of a vector. -/
def energy {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  ∑ i, (x i) ^ 2

/-- The quadratic residual after a rank-one subtraction. -/
def residual {ι : Type*} [Fintype ι] (d : ι → ℝ) (L : (ι → ℝ) →ₗ[ℝ] ℝ) (x : ι → ℝ) : ℝ :=
  (∑ i, d i * (x i) ^ 2) - (L x) ^ 2

/-- Interval certificate for the residual on all zero-sum vectors. -/
def Cert {ι : Type*} [Fintype ι] (d : ι → ℝ) (L : (ι → ℝ) →ₗ[ℝ] ℝ) (m M : ℝ) : Prop :=
  ∀ x : ι → ℝ, ∑ i, x i = 0 →
    m * energy x ≤ residual d L x ∧ residual d L x ≤ M * energy x

/-- Width of an interval certificate. -/
def width (m M : ℝ) : ℝ := M - m

/-- Feasibility of a diagonal shift and width bound for a fixed linear functional. -/
def FixedFeasible {ι : Type*} [Fintype ι] (L : (ι → ℝ) →ₗ[ℝ] ℝ) (d : ι → ℝ) (w : ℝ) : Prop :=
  ∃ m M : ℝ, Cert d L m M ∧ width m M ≤ w

/-- Feasibility of a diagonal shift and width bound after choice of a linear functional. -/
def FeasibleWidth {ι : Type*} [Fintype ι] (d : ι → ℝ) (w : ℝ) : Prop :=
  ∃ (L : (ι → ℝ) →ₗ[ℝ] ℝ) (m M : ℝ), Cert d L m M ∧ width m M ≤ w

/-- Each interval certificate on a space with two different coordinates has nonnegative width. -/
theorem cert_width_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} {L : (ι → ℝ) →ₗ[ℝ] ℝ} {m M : ℝ}
    (a b : ι) (hab : a ≠ b) (hcert : Cert d L m M) :
    0 ≤ width m M := by
  let x : ι → ℝ := SpectralSwapMargin.diff a b
  have hx : ∑ i, x i = 0 := SpectralSwapMargin.zero_sum_diff a b
  have hxa : x a = 1 := by
    simp [x, SpectralSwapMargin.diff, SpectralSwapMargin.unit, hab]
  have hpos : 0 < energy x := by
    have hle : (x a) ^ 2 ≤ energy x :=
      Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ a)
    rw [hxa] at hle
    linarith
  obtain ⟨hl, hu⟩ := hcert x hx
  have hmM : m ≤ M := le_of_mul_le_mul_right (hl.trans hu) hpos
  unfold width
  linarith

/-- Each interval certificate on `V` has nonnegative width. -/
theorem cert_width_nonneg_V {d : V → ℝ} {L : (V → ℝ) →ₗ[ℝ] ℝ} {m M : ℝ}
    (hcert : Cert d L m M) : 0 ≤ width m M :=
  cert_width_nonneg (0 : V) 1 (by decide) hcert

/-- A convex combination of diagonal shifts gives the same convex combination
of residuals for a fixed linear functional. -/
theorem residual_affine {ι : Type*} [Fintype ι]
    (d₁ d₂ : ι → ℝ) (L : (ι → ℝ) →ₗ[ℝ] ℝ) (x : ι → ℝ) {a b : ℝ} (hab : a + b = 1) :
    residual (a • d₁ + b • d₂) L x = a * residual d₁ L x + b * residual d₂ L x := by
  unfold residual
  have hsum :
      ∑ i, (a * d₁ i + b * d₂ i) * (x i) ^ 2 =
        a * (∑ i, d₁ i * (x i) ^ 2) + b * (∑ i, d₂ i * (x i) ^ 2) := by
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsum]
  have hsq : (L x) ^ 2 = (a + b) * (L x) ^ 2 := by rw [hab, one_mul]
  linarith

/-- Convex combinations of interval certificates stay valid for a fixed linear functional. -/
theorem cert_convex_fixed_L {ι : Type*} [Fintype ι]
    {d₁ d₂ : ι → ℝ} {L : (ι → ℝ) →ₗ[ℝ] ℝ} {m₁ M₁ m₂ M₂ a b : ℝ}
    (h₁ : Cert d₁ L m₁ M₁) (h₂ : Cert d₂ L m₂ M₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Cert (a • d₁ + b • d₂) L (a * m₁ + b * m₂) (a * M₁ + b * M₂) := by
  intro x hx
  obtain ⟨hl₁, hu₁⟩ := h₁ x hx
  obtain ⟨hl₂, hu₂⟩ := h₂ x hx
  rw [residual_affine d₁ d₂ L x hab]
  constructor <;> nlinarith

/-- The feasible set of diagonal shifts and widths stays convex for a fixed linear functional. -/
theorem fixed_L_feasible_convex {ι : Type*} [Fintype ι] (L : (ι → ℝ) →ₗ[ℝ] ℝ) :
    Convex ℝ {p : (ι → ℝ) × ℝ | FixedFeasible L p.1 p.2} := by
  rintro ⟨d₁, w₁⟩ ⟨m₁, M₁, hc₁, hw₁⟩ ⟨d₂, w₂⟩ ⟨m₂, M₂, hc₂, hw₂⟩ a b ha hb hab
  refine ⟨a * m₁ + b * m₂, a * M₁ + b * M₂,
    cert_convex_fixed_L hc₁ hc₂ ha hb hab, ?_⟩
  simp only [width, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hw₁ hw₂ ⊢
  nlinarith

/-- First endpoint diagonal shift `(1, 0, 0, 0)`. -/
def d0 : V → ℝ := ![1, 0, 0, 0]

/-- Second endpoint diagonal shift `(0, 1, 0, 0)`. -/
def d1 : V → ℝ := ![0, 1, 0, 0]

/-- Midpoint diagonal shift `(1/2, 1/2, 0, 0)`. -/
noncomputable def dMid : V → ℝ := ![1 / 2, 1 / 2, 0, 0]

/-- The midpoint diagonal shift equals the average of `d0` and `d1`. -/
theorem dMid_eq_midpoint : (1 / 2 : ℝ) • d0 + (1 / 2 : ℝ) • d1 = dMid := by
  funext i
  fin_cases i <;> norm_num [d0, d1, dMid]

/-- Coordinate projection onto coordinate `0`. -/
def L0 : (V → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (0 : V)

/-- Coordinate projection onto coordinate `1`. -/
def L1 : (V → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (1 : V)

/-- Diagonal shift `d0` gives width `0` with projection `L0`. -/
theorem cert_d0 : Cert d0 L0 0 0 := by
  intro x _
  have hres : residual d0 L0 x = 0 := by
    simp [residual, d0, L0, Fin.sum_univ_four]
  rw [hres]
  simp

/-- Diagonal shift `d1` gives width `0` with projection `L1`. -/
theorem cert_d1 : Cert d1 L1 0 0 := by
  intro x _
  have hres : residual d1 L1 x = 0 := by
    simp [residual, d1, L1, Fin.sum_univ_four]
  rw [hres]
  simp

/-- Width `0` is feasible at `d0`. -/
theorem feasible_d0 : FeasibleWidth d0 0 :=
  ⟨L0, 0, 0, cert_d0, by simp [width]⟩

/-- Width `0` is feasible at `d1`. -/
theorem feasible_d1 : FeasibleWidth d1 0 :=
  ⟨L1, 0, 0, cert_d1, by simp [width]⟩

/-- Zero-sum test vector `(0, 0, 1, -1)` for the lower bound at `dMid`. -/
def testVec : V → ℝ := ![0, 0, 1, -1]

/-- The lower endpoint `m` for `dMid` satisfies `m ≤ 0`. -/
theorem dMid_lower_le_zero {L : (V → ℝ) →ₗ[ℝ] ℝ} {m M : ℝ}
    (hcert : Cert dMid L m M) : m ≤ 0 := by
  have hsum : ∑ i : V, testVec i = 0 := by
    simp only [testVec, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hl := (hcert testVec hsum).1
  have he : energy testVec = 2 := by
    simp only [energy, testVec, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hres : residual dMid L testVec = -(L testVec) ^ 2 := by
    simp only [residual, dMid, testVec, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [he, hres] at hl
  nlinarith [sq_nonneg (L testVec)]

/-- Two-dimensional zero-sum plane `(t, u, -(t + u)/2, -(t + u)/2)`. -/
noncomputable def plane (t u : ℝ) : V → ℝ := ![t, u, -(t + u) / 2, -(t + u) / 2]

/-- Linear map from `Fin 2 → ℝ` onto the zero-sum plane. -/
noncomputable def planeMap : (Fin 2 → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun c := plane (c 0) (c 1)
  map_add' c₁ c₂ := by
    funext i
    fin_cases i <;> simp [plane] <;> ring
  map_smul' a c := by
    funext i
    fin_cases i <;> simp [plane] <;> ring

/-- The coordinate sum on `plane` is zero. -/
theorem plane_zero_sum (t u : ℝ) : ∑ i : V, plane t u i = 0 := by
  simp only [plane, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Energy bounds on `plane` in terms of `t ^ 2 + u ^ 2`. -/
theorem plane_energy_bounds (t u : ℝ) :
    t ^ 2 + u ^ 2 ≤ energy (plane t u) ∧ energy (plane t u) ≤ 2 * (t ^ 2 + u ^ 2) := by
  have he : energy (plane t u) = t ^ 2 + u ^ 2 + (t + u) ^ 2 / 2 := by
    simp only [energy, plane, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [he]
  constructor <;> nlinarith [sq_nonneg (t + u), sq_nonneg (t - u)]

/-- The diagonal term of `dMid` on `plane`. -/
theorem plane_quad_dMid (t u : ℝ) :
    ∑ i : V, dMid i * (plane t u i) ^ 2 = (t ^ 2 + u ^ 2) / 2 := by
  simp only [dMid, plane, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Each linear functional vanishes at a nonzero point of `plane`. -/
theorem exists_plane_kernel (L : (V → ℝ) →ₗ[ℝ] ℝ) :
    ∃ t u : ℝ, 0 < t ^ 2 + u ^ 2 ∧ L (plane t u) = 0 := by
  let F : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) :=
    { toFun := fun c _ => L (planeMap c)
      map_add' := fun c₁ c₂ => by
        funext _
        simp [map_add]
      map_smul' := fun a c => by
        funext _
        simp [map_smul] }
  obtain ⟨c, hc, hFc, _⟩ := SpectralWidthMinimax.kernel_top (by decide : 1 < 2) F
  refine ⟨c 0, c 1, ?_, ?_⟩
  · have hpos := SpectralWidthMinimax.energy_pos hc
    simpa [SpectralWidthMinimax.energy, Fin.sum_univ_two] using hpos
  · exact congrFun hFc 0

/-- The right endpoint `M` for `dMid` satisfies `1/4 ≤ M`. -/
theorem dMid_upper_ge_quarter {L : (V → ℝ) →ₗ[ℝ] ℝ} {m M : ℝ}
    (hcert : Cert dMid L m M) : (1 / 4 : ℝ) ≤ M := by
  obtain ⟨t, u, htu, hL⟩ := exists_plane_kernel L
  let x : V → ℝ := plane t u
  have hsum : ∑ i : V, x i = 0 := plane_zero_sum t u
  obtain ⟨heL, heU⟩ := plane_energy_bounds t u
  have hu := (hcert x hsum).2
  have hres : residual dMid L x = (t ^ 2 + u ^ 2) / 2 := by
    simp [residual, x, hL, plane_quad_dMid]
  rw [hres] at hu
  have hM0 : 0 ≤ M := by nlinarith
  nlinarith

/-- Each certificate for `dMid` has width `1/4` or more. -/
theorem dMid_width_ge_quarter {L : (V → ℝ) →ₗ[ℝ] ℝ} {m M : ℝ}
    (hcert : Cert dMid L m M) : (1 / 4 : ℝ) ≤ width m M := by
  have hl := dMid_lower_le_zero hcert
  have hu := dMid_upper_ge_quarter hcert
  unfold width
  linarith

/-- Each feasible width at `dMid` satisfies `1/4 ≤ w`. -/
theorem dMid_feasible_ge_quarter {w : ℝ} (hf : FeasibleWidth dMid w) :
    (1 / 4 : ℝ) ≤ w := by
  obtain ⟨L, m, M, hcert, hw⟩ := hf
  linarith [dMid_width_ge_quarter hcert]

/-- Optimal rank-one functional `(x 0 - x 1) / 2` for `dMid`. -/
noncomputable def LMid : (V → ℝ) →ₗ[ℝ] ℝ where
  toFun x := (x 0 - x 1) / 2
  map_add' x y := by
    simp only [Pi.add_apply]
    ring
  map_smul' a x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Explicit residual formula for `dMid` with functional `LMid`. -/
theorem residual_dMid_LMid (x : V → ℝ) :
    residual dMid LMid x = (x 0 + x 1) ^ 2 / 4 := by
  simp only [residual, dMid, LMid, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_four,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Diagonal shift `dMid` gives width `1/4` with functional `LMid`. -/
theorem cert_dMid_LMid : Cert dMid LMid 0 (1 / 4) := by
  intro x hx
  rw [residual_dMid_LMid]
  simp only [energy, Fin.sum_univ_four] at hx ⊢
  have hneg : x 0 + x 1 = -(x 2 + x 3) := by linarith
  have hsq : (x 0 + x 1) ^ 2 = (x 2 + x 3) ^ 2 := by
    rw [hneg]
    ring
  constructor
  · nlinarith [sq_nonneg (x 0 + x 1)]
  · nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 2 - x 3), hsq]

/-- Width `1/4` is feasible at `dMid`. -/
theorem feasible_dMid_quarter : FeasibleWidth dMid (1 / 4) :=
  ⟨LMid, 0, 1 / 4, cert_dMid_LMid, by norm_num [width]⟩

/-- The minimum feasible width at `dMid` equals `1/4`. -/
theorem dMid_optimal_width :
    FeasibleWidth dMid (1 / 4) ∧ ∀ w : ℝ, FeasibleWidth dMid w → (1 / 4 : ℝ) ≤ w :=
  ⟨feasible_dMid_quarter, fun _ => dMid_feasible_ge_quarter⟩

/-- Midpoint witness that convexity fails after choice of the linear functional. -/
theorem midpoint_breaks_convexity :
    FeasibleWidth d0 0 ∧ FeasibleWidth d1 0 ∧
      ¬ FeasibleWidth ((1 / 2 : ℝ) • d0 + (1 / 2 : ℝ) • d1) 0 := by
  refine ⟨feasible_d0, feasible_d1, ?_⟩
  rw [dMid_eq_midpoint]
  intro hf
  have hq := dMid_feasible_ge_quarter hf
  norm_num at hq

/-- The feasible set of diagonal shifts and widths after rank-one fit is not convex. -/
theorem feasible_not_convex :
    ¬ Convex ℝ {p : (V → ℝ) × ℝ | FeasibleWidth p.1 p.2} := by
  intro hconv
  have hmid := hconv (x := (d0, 0)) feasible_d0 (y := (d1, 0)) feasible_d1
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  change FeasibleWidth ((1 / 2 : ℝ) • d0 + (1 / 2 : ℝ) • d1)
    ((1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 0) at hmid
  rw [show (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 0 = 0 by norm_num] at hmid
  exact midpoint_breaks_convexity.2.2 hmid

/-- Vertex potentials and diagonal shifts cancel on disjoint zero-sum vectors. -/
theorem bil_shift_disjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → ℝ) (p d : ι → ℝ) (u v : ι → ℝ)
    (hu : ∑ i, u i = 0) (hv : ∑ i, v i = 0)
    (hdisj : ∀ i, u i * v i = 0) :
    SpectralSwapMargin.bil (fun i j => R i j + p i + p j + if i = j then d i else 0) u v =
      SpectralSwapMargin.bil R u v := by
  have h1 : ∑ i, ∑ j, p i * u i * v j = 0 := by
    simp [← Finset.mul_sum, hv]
  have h2 : ∑ i, ∑ j, p j * u i * v j = 0 := by
    rw [Finset.sum_comm]
    have hrewrite : ∀ j : ι, ∑ i : ι, p j * u i * v j = (p j * v j) * ∑ i : ι, u i := by
      intro j
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp [hrewrite, hu]
  have h3 : ∑ i, ∑ j, (if i = j then d i else 0) * u i * v j = 0 := by
    have hinner : ∀ i : ι,
        ∑ j : ι, (if i = j then d i else 0) * u i * v j = d i * (u i * v i) := by
      intro i
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    simp_rw [hinner, hdisj, mul_zero, Finset.sum_const_zero]
  unfold SpectralSwapMargin.bil
  have hexp : ∀ i j : ι,
      (R i j + p i + p j + if i = j then d i else 0) * u i * v j =
        R i j * u i * v j + p i * u i * v j + p j * u i * v j +
          (if i = j then d i else 0) * u i * v j := by
    intro i j
    ring
  simp only [hexp, Finset.sum_add_distrib, h1, h2, h3, add_zero]

/-- Vertex potentials and diagonal shifts cancel on disjoint exchanges. -/
theorem bil_shift_diff_disjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → ℝ) (p d : ι → ℝ) (a y x b : ι)
    (hax : a ≠ x) (hab : a ≠ b) (hyx : y ≠ x) (hyb : y ≠ b) :
    SpectralSwapMargin.bil (fun i j => R i j + p i + p j + if i = j then d i else 0)
      (SpectralSwapMargin.diff a y) (SpectralSwapMargin.diff x b) =
      SpectralSwapMargin.bil R (SpectralSwapMargin.diff a y) (SpectralSwapMargin.diff x b) := by
  apply bil_shift_disjoint R p d _ _ (SpectralSwapMargin.zero_sum_diff a y)
    (SpectralSwapMargin.zero_sum_diff x b)
  intro i
  by_cases hia : i = a
  · subst hia
    simp [SpectralSwapMargin.diff, SpectralSwapMargin.unit, hax, hab]
  · by_cases hiy : i = y
    · subst hiy
      simp [SpectralSwapMargin.diff, SpectralSwapMargin.unit, hyx, hyb]
    · simp [SpectralSwapMargin.diff, SpectralSwapMargin.unit, hia, hiy]

/-- On a zero-sum vector, only the diagonal term contributes to the change in the quadratic value. -/
theorem bil_shift_quad {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → ℝ) (p d f : ι → ℝ) (hf : ∑ i, f i = 0) :
    SpectralSwapMargin.bil (fun i j => R i j + p i + p j + if i = j then d i else 0) f f =
      SpectralSwapMargin.bil R f f + ∑ i, d i * (f i) ^ 2 := by
  have h1 : ∑ i, ∑ j, p i * f i * f j = 0 := by
    simp [← Finset.mul_sum, hf]
  have h2 : ∑ i, ∑ j, p j * f i * f j = 0 := by
    rw [Finset.sum_comm]
    have hrewrite : ∀ j : ι, ∑ i : ι, p j * f i * f j = (p j * f j) * ∑ i : ι, f i := by
      intro j
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp [hrewrite, hf]
  have h3 : ∑ i, ∑ j, (if i = j then d i else 0) * f i * f j = ∑ i, d i * (f i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  unfold SpectralSwapMargin.bil
  have hexp : ∀ i j : ι,
      (R i j + p i + p j + if i = j then d i else 0) * f i * f j =
        R i j * f i * f j + p i * f i * f j + p j * f i * f j +
          (if i = j then d i else 0) * f i * f j := by
    intro i j
    ring
  simp only [hexp, Finset.sum_add_distrib, h1, h2, h3, add_zero]

#print axioms cert_width_nonneg
#print axioms cert_width_nonneg_V
#print axioms cert_convex_fixed_L
#print axioms fixed_L_feasible_convex
#print axioms cert_d0
#print axioms cert_d1
#print axioms dMid_lower_le_zero
#print axioms dMid_upper_ge_quarter
#print axioms dMid_width_ge_quarter
#print axioms cert_dMid_LMid
#print axioms dMid_optimal_width
#print axioms midpoint_breaks_convexity
#print axioms feasible_not_convex
#print axioms bil_shift_disjoint
#print axioms bil_shift_diff_disjoint
#print axioms bil_shift_quad

end DiagonalWidth
