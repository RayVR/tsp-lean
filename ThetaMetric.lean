import Mathlib.Data.Nat.Dist
import Mathlib.Tactic

/-!
# Three-rail distance

The distance uses the shorter route through one of the two rail hubs.
-/

namespace ThetaMetric

/-- The distance between two rail vertices. -/
def dist {V : Type*} (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ) (u v : V) : ℝ :=
  if lane u = lane v then (Nat.dist (pos u) (pos v) : ℝ)
  else min ((pos u : ℝ) + pos v) (2 * (h : ℝ) - pos u - pos v)

/-- Natural distance equals the absolute difference of real coordinates. -/
theorem natDist_cast (a b : ℕ) :
    (Nat.dist a b : ℝ) = |(a : ℝ) - b| := by
  by_cases hab : a ≤ b
  · have hr : (a : ℝ) ≤ b := by exact_mod_cast hab
    simp [Nat.dist_eq_sub_of_le hab, Nat.cast_sub hab,
      abs_of_nonpos (sub_nonpos.mpr hr)]
  · have hba : b ≤ a := Nat.le_of_not_ge hab
    have hr : (b : ℝ) ≤ a := by exact_mod_cast hba
    simp [Nat.dist_comm a b, Nat.dist_eq_sub_of_le hba, Nat.cast_sub hba,
      abs_of_nonneg (sub_nonneg.mpr hr)]

private def cross (h : ℝ) (x y : ℝ) : ℝ :=
  min (x + y) (2 * h - x - y)

private theorem cross_nonneg {h x y : ℝ}
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hxh : x ≤ h) (hyh : y ≤ h) :
    0 ≤ cross h x y := by
  rw [cross, le_min_iff]
  constructor <;> linarith

private theorem cross_left {h x y z : ℝ} :
    cross h x z ≤ |x - y| + cross h y z := by
  rcases min_choice (y + z) (2 * h - y - z) with hy | hy
  · change min (x + z) (2 * h - x - z) ≤
      |x - y| + min (y + z) (2 * h - y - z)
    rw [hy]
    calc
      min (x + z) (2 * h - x - z) ≤ x + z := min_le_left _ _
      _ ≤ |x - y| + (y + z) := by
        have ha := le_abs_self (x - y)
        linarith
  · change min (x + z) (2 * h - x - z) ≤
      |x - y| + min (y + z) (2 * h - y - z)
    rw [hy]
    calc
      min (x + z) (2 * h - x - z) ≤ 2 * h - x - z := min_le_right _ _
      _ ≤ |x - y| + (2 * h - y - z) := by
        have ha := neg_le_abs (x - y)
        linarith

private theorem cross_right {h x y z : ℝ} :
    cross h x z ≤ cross h x y + |y - z| := by
  have hxz : cross h x z = cross h z x := by
    unfold cross
    congr 1 <;> ring
  have hxy : cross h x y = cross h y x := by
    unfold cross
    congr 1 <;> ring
  rw [hxz, hxy]
  simpa [abs_sub_comm, add_comm] using
    (cross_left (h := h) (x := z) (y := y) (z := x))

private theorem direct_le_cross_sum {h x y z : ℝ}
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hz0 : 0 ≤ z)
    (hxh : x ≤ h) (hyh : y ≤ h) (hzh : z ≤ h) :
    |x - z| ≤ cross h x y + cross h y z := by
  rcases min_choice (x + y) (2 * h - x - y) with hxy | hxy <;>
    rcases min_choice (y + z) (2 * h - y - z) with hyz | hyz <;>
    rw [cross, hxy, cross, hyz] <;>
    rw [abs_le] <;>
    constructor <;> linarith

private theorem cross_triangle {h x y z : ℝ}
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hz0 : 0 ≤ z)
    (hyh : y ≤ h) :
    cross h x z ≤ cross h x y + cross h y z := by
  rcases min_choice (x + y) (2 * h - x - y) with hxy | hxy <;>
    rcases min_choice (y + z) (2 * h - y - z) with hyz | hyz
  · change min (x + z) (2 * h - x - z) ≤
      min (x + y) (2 * h - x - y) + min (y + z) (2 * h - y - z)
    rw [hxy, hyz]
    exact le_trans (min_le_left _ _) (by linarith)
  · change min (x + z) (2 * h - x - z) ≤
      min (x + y) (2 * h - x - y) + min (y + z) (2 * h - y - z)
    rw [hxy, hyz]
    exact le_trans (min_le_right _ _) (by linarith)
  · change min (x + z) (2 * h - x - z) ≤
      min (x + y) (2 * h - x - y) + min (y + z) (2 * h - y - z)
    rw [hxy, hyz]
    exact le_trans (min_le_right _ _) (by linarith)
  · change min (x + z) (2 * h - x - z) ≤
      min (x + y) (2 * h - x - y) + min (y + z) (2 * h - y - z)
    rw [hxy, hyz]
    exact le_trans (min_le_right _ _) (by linarith)

/-- Vertices on one rail use the direct rail distance. -/
@[simp] theorem dist_same {V : Type*} (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    {u v : V} (huv : lane u = lane v) :
    dist h lane pos u v = (Nat.dist (pos u) (pos v) : ℝ) := by
  simp [dist, huv]

/-- Vertices on different rails use the shorter hub route. -/
theorem dist_cross {V : Type*} (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    {u v : V} (huv : lane u ≠ lane v) :
    dist h lane pos u v =
      min ((pos u : ℝ) + pos v) (2 * (h : ℝ) - pos u - pos v) := by
  simp [dist, huv]

/-- The distance is symmetric. -/
theorem dist_symm {V : Type*} (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    (u v : V) : dist h lane pos u v = dist h lane pos v u := by
  by_cases huv : lane u = lane v
  · rw [dist_same h lane pos huv, dist_same h lane pos huv.symm]
    exact_mod_cast Nat.dist_comm (pos u) (pos v)
  · have hvu : lane v ≠ lane u := Ne.symm huv
    rw [dist_cross h lane pos huv, dist_cross h lane pos hvu]
    congr 1 <;> ring

/-- The distance of a vertex from itself is zero. -/
@[simp] theorem dist_self {V : Type*} (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    (u : V) : dist h lane pos u u = 0 := by
  simp [dist]

/-- Each distance is nonnegative. -/
theorem dist_nonneg {V : Type*} (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    (hpos : ∀ u, pos u ≤ h) (u v : V) : 0 ≤ dist h lane pos u v := by
  by_cases huv : lane u = lane v
  · simp [dist, huv]
  · rw [dist_cross h lane pos huv]
    apply cross_nonneg
    · positivity
    · positivity
    · exact_mod_cast hpos u
    · exact_mod_cast hpos v

/-- The triangle inequality applies to the distance. -/
theorem dist_triangle {V : Type*} (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ)
    (hpos : ∀ u, pos u ≤ h) (u v w : V) :
    dist h lane pos u w ≤ dist h lane pos u v + dist h lane pos v w := by
  have hu0 : (0 : ℝ) ≤ pos u := by positivity
  have hv0 : (0 : ℝ) ≤ pos v := by positivity
  have hw0 : (0 : ℝ) ≤ pos w := by positivity
  have huh : (pos u : ℝ) ≤ h := by exact_mod_cast hpos u
  have hvh : (pos v : ℝ) ≤ h := by exact_mod_cast hpos v
  have hwh : (pos w : ℝ) ≤ h := by exact_mod_cast hpos w
  by_cases huv : lane u = lane v
  · by_cases hvw : lane v = lane w
    · have huw : lane u = lane w := huv.trans hvw
      simp only [dist_same h lane pos huv, dist_same h lane pos hvw,
        dist_same h lane pos huw, natDist_cast]
      exact abs_sub_le _ _ _
    · have huw : lane u ≠ lane w := fun huw => hvw (huv.symm.trans huw)
      rw [dist_same h lane pos huv, dist_cross h lane pos hvw,
        dist_cross h lane pos huw, natDist_cast]
      exact cross_left
  · by_cases hvw : lane v = lane w
    · have huw : lane u ≠ lane w := fun huw => huv (huw.trans hvw.symm)
      rw [dist_cross h lane pos huv, dist_same h lane pos hvw,
        dist_cross h lane pos huw, natDist_cast]
      exact cross_right
    · by_cases huw : lane u = lane w
      · rw [dist_same h lane pos huw, dist_cross h lane pos huv,
          dist_cross h lane pos hvw, natDist_cast]
        exact direct_le_cross_sum hu0 hv0 hw0 huh hvh hwh
      · rw [dist_cross h lane pos huw, dist_cross h lane pos huv,
          dist_cross h lane pos hvw]
        exact cross_triangle hu0 hv0 hw0 hvh

#print axioms dist_symm
#print axioms dist_self
#print axioms dist_nonneg
#print axioms dist_triangle

end ThetaMetric
