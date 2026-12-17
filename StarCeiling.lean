import LocalSpectralMargin
import OrdinaryProjectedExclusion

/-!
# The limit of the two star certificates

The two certificate types use the same strict inequalities on the cost table.
The equal surrogate gives this limit.
-/

namespace StarCeiling

open SpectralSwapMargin

/-- The two directions of each permitted replacement have a positive difference. -/
def StrictTwoStar {V : Type*} (c : V → V → ℝ) (a b x : V) : Prop :=
  ∀ y, y ≠ a → y ≠ b → y ≠ x →
    0 < gain c a b x y ∧ 0 < gain c a b y x

/-- A local spectral condition gives the strict condition on the cost table. -/
theorem strictTwoStar_of_local {V : Type*} {c s : V → V → ℝ} {a b x : V}
    (hgain : ∀ y, y ≠ a → y ≠ b → y ≠ x →
      |gain c a b x y - gain s a b x y| < gain s a b x y ∧
      |gain c a b y x - gain s a b y x| < gain s a b y x) :
    StrictTwoStar c a b x := by
  intro y hya hyb hyx
  obtain ⟨h₁, h₂⟩ := hgain y hya hyb hyx
  constructor
  · have ha := neg_le_abs (gain c a b x y - gain s a b x y)
    linarith
  · have ha := neg_le_abs (gain c a b y x - gain s a b y x)
    linarith

/-- The equal local surrogate and the strict condition are equivalent. -/
theorem local_exact_iff {V : Type*} (c : V → V → ℝ) (a b x : V) :
    (∀ y, y ≠ a → y ≠ b → y ≠ x →
      |gain c a b x y - gain c a b x y| < gain c a b x y ∧
      |gain c a b y x - gain c a b y x| < gain c a b y x) ↔
      StrictTwoStar c a b x := by
  simp [StrictTwoStar]

/-- A projection certificate gives the strict condition on its ordinary costs. -/
theorem strictTwoStar_of_projected {V : Type*} {p t R : V → V → ℝ} {a b x : V}
    (hp : ∀ i j, 0 ≤ p i j) (hR : ∀ i j, 0 ≤ R i j)
    (hrad : ∀ i j, t i j ^ 2 ≤ 2 * p i j * R i j + R i j ^ 2)
    (hgain : ∀ y, y ≠ a → y ≠ b → y ≠ x →
      R a x + R b y < gain p a b x y ∧
      R a y + R b x < gain p a b y x) :
    StrictTwoStar (fun i j => OrdinaryProjectedExclusion.ordinary (p i j) (t i j)) a b x := by
  intro y hya hyb hyx
  obtain ⟨h₁, h₂⟩ := hgain y hya hyb hyx
  constructor
  · have hl := OrdinaryProjectedExclusion.gain_lower p t a b x y (R a x) (R b y)
      (hp a x) (hp b y) (hR a x) (hR b y) (hrad a x) (hrad b y)
    linarith
  · have hl := OrdinaryProjectedExclusion.gain_lower p t a b y x (R a y) (R b x)
      (hp a y) (hp b x) (hR a y) (hR b x) (hrad a y) (hrad b x)
    linarith

/-- A nonnegative table equals its ordinary surrogate when the transverse part is zero. -/
theorem ordinary_self {V : Type*} {c : V → V → ℝ} (hc : ∀ i j, 0 ≤ c i j) :
    (fun i j => OrdinaryProjectedExclusion.ordinary (c i j) 0) = c := by
  funext i j
  simp [OrdinaryProjectedExclusion.ordinary, Real.sqrt_sq_eq_abs, abs_of_nonneg (hc i j)]

/-- The equal projection surrogate and the strict condition are equivalent. -/
theorem projected_exact_iff {V : Type*} {c : V → V → ℝ} (hc : ∀ i j, 0 ≤ c i j)
    (a b x : V) :
    (∀ y, y ≠ a → y ≠ b → y ≠ x →
      0 + 0 < gain c a b x y ∧ 0 + 0 < gain c a b y x) ↔
      StrictTwoStar (fun i j => OrdinaryProjectedExclusion.ordinary (c i j) 0) a b x := by
  rw [ordinary_self hc]
  simp [StrictTwoStar]

/-- Add one vertex value to the two endpoints of each cost. -/
def gauge {V : Type*} (c : V → V → ℝ) (p : V → ℝ) (i j : V) : ℝ :=
  c i j + p i + p j

/-- Added vertex values do not change the replacement difference. -/
@[simp] theorem gain_gauge {V : Type*} (c : V → V → ℝ) (p : V → ℝ)
    (a b x y : V) : gain (gauge c p) a b x y = gain c a b x y := by
  simp [gain, gauge]
  ring

/-- Added vertex values do not change the strict star condition. -/
@[simp] theorem strictTwoStar_gauge_iff {V : Type*} (c : V → V → ℝ) (p : V → ℝ)
    (a b x : V) : StrictTwoStar (gauge c p) a b x ↔ StrictTwoStar c a b x := by
  simp [StrictTwoStar]

/-- This Boolean function decides the strict star condition with integer arithmetic. -/
def integerTest {n : ℕ} (c : Fin n → Fin n → ℤ) (a b x : Fin n) : Bool :=
  decide (∀ y, y ≠ a → y ≠ b → y ≠ x →
    c a x + c b y < c a b + c x y ∧
    c a y + c b x < c a b + c y x)

/-- The integer decision is equivalent to the strict condition after casts to ℝ. -/
theorem integerTest_eq_true_iff {n : ℕ} (c : Fin n → Fin n → ℤ) (a b x : Fin n) :
    integerTest c a b x = true ↔
      StrictTwoStar (fun i j => (c i j : ℝ)) a b x := by
  simp only [integerTest, decide_eq_true_eq]
  constructor
  · intro h y hya hyb hyx
    obtain ⟨h₁, h₂⟩ := h y hya hyb hyx
    change 0 < (c a b : ℝ) + c x y - c a x - c b y ∧
      0 < (c a b : ℝ) + c y x - c a y - c b x
    have h₁' : (c a x : ℝ) + c b y < c a b + c x y := by exact_mod_cast h₁
    have h₂' : (c a y : ℝ) + c b x < c a b + c y x := by exact_mod_cast h₂
    constructor
    · linarith
    · linarith
  · intro h y hya hyb hyx
    obtain ⟨h₁, h₂⟩ := h y hya hyb hyx
    change 0 < (c a b : ℝ) + c x y - c a x - c b y at h₁
    change 0 < (c a b : ℝ) + c y x - c a y - c b x at h₂
    have h₁' : (c a x : ℝ) + c b y < c a b + c x y := by linarith
    have h₂' : (c a y : ℝ) + c b x < c a b + c y x := by linarith
    constructor
    · exact_mod_cast h₁'
    · exact_mod_cast h₂'

/-- Add one integer vertex value to the two endpoints of each cost. -/
def integerGauge {n : ℕ} (c : Fin n → Fin n → ℤ) (p : Fin n → ℤ)
    (i j : Fin n) : ℤ := c i j + p i + p j

/-- Added integer vertex values do not change the executable decision. -/
@[simp] theorem integerTest_gauge {n : ℕ} (c : Fin n → Fin n → ℤ) (p : Fin n → ℤ)
    (a b x : Fin n) : integerTest (integerGauge c p) a b x = integerTest c a b x := by
  apply Bool.eq_iff_iff.mpr
  rw [integerTest_eq_true_iff, integerTest_eq_true_iff]
  have heq : (fun i j => (integerGauge c p i j : ℝ)) =
      gauge (fun i j => (c i j : ℝ)) (fun i => (p i : ℝ)) := by
    funext i j
    norm_num [integerGauge, gauge]
  rw [heq]
  exact strictTwoStar_gauge_iff (fun i j => (c i j : ℝ)) (fun i => (p i : ℝ)) a b x

#print axioms strictTwoStar_of_local
#print axioms local_exact_iff
#print axioms strictTwoStar_of_projected
#print axioms projected_exact_iff
#print axioms strictTwoStar_gauge_iff
#print axioms integerTest_eq_true_iff
#print axioms integerTest_gauge

end StarCeiling
