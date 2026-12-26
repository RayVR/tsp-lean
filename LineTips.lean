import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Unit distances from collinear points

Put the base points on an interval of length less than one half.
For each prescribed pair take the upper intersection of the two
unit circles. It has exactly those two base points at distance one.
Two upper points are always closer than one.
-/

namespace RailBridge.UnitPlane
open Finset
noncomputable section

/-- Squared Euclidean distance in the plane. -/
def square (p q : ℝ × ℝ) : ℝ := (p.1 - q.1)^2 + (p.2 - q.2)^2

theorem square_comm (p q : ℝ × ℝ) : square p q = square q p := by
  unfold square
  ring

variable {m : ℕ} [NeZero m]

/-- Equal spacing allows one direction for each gap on the line. -/
def coord (x : ZMod m) : ℝ := (x.val : ℝ) / (4 * m)

def base (x : ZMod m) : ℝ × ℝ := (coord x,0)

def tip (x y : ZMod m) : ℝ × ℝ :=
  ((coord x + coord y)/2, Real.sqrt (1 - ((coord x - coord y)/2)^2))

private theorem coord_bounds (x : ZMod m) : 0 ≤ coord x ∧ coord x ≤ 1/4 := by
  have hm : 0 < m := NeZero.pos _
  constructor
  · unfold coord
    positivity
  unfold coord
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have hv : (x.val : ℝ) < m := by exact_mod_cast ZMod.val_lt x
  linarith

theorem coord_injective : Function.Injective (coord (m := m)) := by
  have hm : 0 < m := NeZero.pos _
  intro x y h
  unfold coord at h
  have hv := (div_left_inj' (by positivity : (4 : ℝ) * m ≠ 0)).mp h
  exact ZMod.val_injective _ (by exact_mod_cast hv)

theorem base_injective : Function.Injective (base (m := m)) :=
  fun _ _ h => coord_injective (congrArg Prod.fst h)

private theorem tip_level (x y : ZMod m) :
    (tip x y).2 ^ 2 = 1 - ((coord x - coord y)/2)^2 ∧
    1/2 ≤ (tip x y).2 ∧ (tip x y).2 ≤ 1 := by
  let r := 1 - ((coord x - coord y)/2)^2
  have hx := coord_bounds x
  have hy := coord_bounds y
  have hlo : 1/4 ≤ r := by
    unfold r
    nlinarith [mul_nonneg (show (0:ℝ) ≤ 1/4 - (coord x - coord y) by linarith)
      (show (0:ℝ) ≤ 1/4 + (coord x - coord y) by linarith)]
  have hi : r ≤ 1 := sub_le_self _ (sq_nonneg _)
  have he := Real.sq_sqrt ((by norm_num : (0:ℝ) ≤ 1/4).trans hlo)
  change Real.sqrt r ^ 2 = r ∧ 1/2 ≤ Real.sqrt r ∧ Real.sqrt r ≤ 1
  exact ⟨he,Real.le_sqrt_of_sq_le (by norm_num; exact hlo),
    Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using hi⟩⟩

theorem base_ne_tip (z x y : ZMod m) : base z ≠ tip x y := by
  intro h
  have hl := (tip_level x y).2.1
  rw [← h] at hl
  norm_num [base] at hl

theorem base_short (x y : ZMod m) : square (base x) (base y) < 1 := by
  have hx := coord_bounds x
  have hy := coord_bounds y
  simp only [square,base]
  nlinarith [mul_nonneg (show (0:ℝ) ≤ 1/4 - (coord x - coord y) by linarith)
    (show (0:ℝ) ≤ 1/4 + (coord x - coord y) by linarith)]

theorem tip_short (x y a b : ZMod m) : square (tip x y) (tip a b) < 1 := by
  have hf (u v : ZMod m) : 0 ≤ (tip u v).1 ∧ (tip u v).1 ≤ 1/4 := by
    simp only [tip]
    constructor <;> linarith [coord_bounds u,coord_bounds v]
  have ha := hf x y
  have hb := hf a b
  have hc := (tip_level x y).2
  have hd := (tip_level a b).2
  have hs (t : ℝ) (hn : -1/2 ≤ t) (hp : t ≤ 1/2) : t^2 ≤ 1/4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hn)]
  unfold square
  linarith [hs ((tip x y).1 - (tip a b).1) (by linarith) (by linarith),
    hs ((tip x y).2 - (tip a b).2) (by linarith) (by linarith)]

/-- A base point has unit distance to the tip precisely at an endpoint. -/
theorem base_tip (z x y : ZMod m) :
    square (base z) (tip x y) = 1 ↔ z = x ∨ z = y := by
  have he : square (base z) (tip x y) - 1 =
      (coord z - coord x) * (coord z - coord y) := by
    change (coord z - (coord x + coord y)/2)^2 + (0 - (tip x y).2)^2 - 1 = _
    rw [zero_sub,neg_sq,(tip_level _ _).1]
    ring
  rw [← sub_eq_zero,he,mul_eq_zero,sub_eq_zero,sub_eq_zero,
    coord_injective.eq_iff,coord_injective.eq_iff]

#print axioms base_tip
#print axioms tip_short

end
end RailBridge.UnitPlane
