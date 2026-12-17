import CappedCharge
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
Three parallel lines in the plane give coordinates for vertices on three rails.
This file gives injectivity and Euclidean distance bounds for these points.
-/

namespace StripGap

noncomputable section

/-- A point in the plane on rail `v` at horizontal coordinate `x`. -/
def point (W : ℝ) (v : Fin 3) (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, W * (v.val : ℝ)]

private theorem dist_point_eq (W : ℝ) (i j : Fin 3) (x y : ℝ) :
    dist (point W i x) (point W j y) =
      Real.sqrt ((x - y) ^ 2 + (W * (i.val : ℝ) - W * (j.val : ℝ)) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [point, Real.dist_eq, sq_abs]

/-- If the rail width is positive, equal points have equal rail and coordinate values. -/
theorem point_inj {W : ℝ} (hW : 0 < W) {i j : Fin 3} {x y : ℝ}
    (h : point W i x = point W j y) : i = j ∧ x = y := by
  have hx : x = y := by
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
    simpa [point] using h0
  have hij : i = j := by
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h
    simp only [point, WithLp.equiv_symm_pi_apply, Matrix.cons_val_one, Matrix.head_cons] at h1
    have hval : (i.val : ℝ) = (j.val : ℝ) := mul_left_cancel₀ hW.ne' h1
    exact Fin.ext (by exact_mod_cast hval)
  exact ⟨hij, hx⟩

/-- The Euclidean distance is not less than the horizontal distance. -/
theorem horizontal {W : ℝ} (_hW : 0 ≤ W) (i j : Fin 3) (x y : ℝ) :
    |x - y| ≤ dist (point W i x) (point W j y) := by
  rw [dist_point_eq, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  linarith [sq_nonneg (W * (i.val : ℝ) - W * (j.val : ℝ))]

/-- Two points on different rails have distance not less than the rail width. -/
theorem vertical {W : ℝ} (hW : 0 ≤ W) {i j : Fin 3} (hij : i ≠ j) (x y : ℝ) :
    W ≤ dist (point W i x) (point W j y) := by
  rw [dist_point_eq, Real.le_sqrt hW (by positivity)]
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hgap : (1 : ℝ) ≤ ((i.val : ℝ) - j.val) ^ 2 := by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hlt
      nlinarith
    · have h1 : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast hgt
      nlinarith
  have hsq : W ^ 2 ≤ (W * (i.val : ℝ) - W * (j.val : ℝ)) ^ 2 := by
    have hfac : (W * (i.val : ℝ) - W * (j.val : ℝ)) ^ 2 =
        W ^ 2 * ((i.val : ℝ) - j.val) ^ 2 := by ring
    rw [hfac]
    nlinarith [sq_nonneg W]
  linarith [sq_nonneg (x - y)]

/-- The Euclidean distance is not more than the horizontal distance plus the vertical bound. -/
theorem upper {W : ℝ} (hW : 0 ≤ W) (i j : Fin 3) (x y : ℝ) :
    dist (point W i x) (point W j y) ≤ |x - y| + if i = j then 0 else 2 * W := by
  rw [dist_point_eq]
  set t : ℝ := if i = j then 0 else 2 * W
  have ht : 0 ≤ t := by
    dsimp [t]
    split_ifs <;> linarith
  have habs : |W * (i.val : ℝ) - W * (j.val : ℝ)| ≤ t := by
    dsimp [t]
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte]
      have hi : (i.val : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
      have hj : (j.val : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
      have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
      have hj0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
      rw [abs_le]
      constructor <;> nlinarith
  have hsq : (W * (i.val : ℝ) - W * (j.val : ℝ)) ^ 2 ≤ t ^ 2 := by
    have hnon : 0 ≤ |W * (i.val : ℝ) - W * (j.val : ℝ)| := abs_nonneg _
    nlinarith [sq_abs (W * (i.val : ℝ) - W * (j.val : ℝ))]
  rw [Real.sqrt_le_left (by linarith [abs_nonneg (x - y)])]
  nlinarith [sq_abs (x - y), abs_nonneg (x - y)]

/-- The Euclidean distance between two rail vertices. -/
def c {V : Type*} (W : ℝ) (lane : V → Fin 3) (pos : V → ℕ) (u v : V) : ℝ :=
  dist (point W (lane u) (pos u : ℝ)) (point W (lane v) (pos v : ℝ))

/-- A unit edge costs at most one plus the two endpoint terms. -/
theorem unit_upper {V : Type} [DecidableEq V] {W : ℝ} (hW : 0 ≤ W)
    (h : ℕ) (lane : V → Fin 3) (pos : V → ℕ) (hp : ∀ u, pos u ≤ h)
    {u v : V} (hd : StretchRails.graphDist h lane pos u v = 1) :
    c W lane pos u v ≤
      1 + (if pos u = 0 ∨ pos u = h then 2 * W else 0) +
        (if pos v = 0 ∨ pos v = h then 2 * W else 0) := by
  have hu := hp u
  have hv := hp v
  have hs := CappedRails.unit_dist_nat hd
  have hd₁ : Nat.dist (pos u) (pos v) ≤ 1 := by
    unfold Nat.dist at *
    omega
  have hed : (Nat.dist (pos u) (pos v) : ℝ) ≤ 1 := by exact_mod_cast hd₁
  refine (upper hW (lane u) (lane v) (pos u : ℝ) (pos v : ℝ)).trans ?_
  rw [← ThetaMetric.natDist_cast]
  by_cases he : lane u = lane v
  · rw [if_pos he]
    split_ifs <;> linarith
  have hend : (pos u = 0 ∨ pos u = h) ∨ (pos v = 0 ∨ pos v = h) := by omega
  rw [if_neg he]
  rcases hend with hx | hx <;> rw [if_pos hx] <;> split_ifs <;> linarith

#print axioms point_inj
#print axioms horizontal
#print axioms vertical
#print axioms upper
#print axioms unit_upper

end

end StripGap
