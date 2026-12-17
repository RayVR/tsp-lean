import StripOffset
import StripPlane

/-!
The offset rail points are a finite rational grid.
-/

namespace StripGap

/-- The site of a rail vertex includes its boundary offset. -/
noncomputable def site {n : ℕ} (h : ℕ) (W : ℝ) (lane : Fin n → Fin 3)
    (pos : Fin n → ℕ) (u : Fin n) : EuclideanSpace ℝ (Fin 2) :=
  point W (lane u) ((pos u : ℝ) + off h pos u)

/-- Positive rail width makes the site map injective. -/
theorem site_injective {n h : ℕ} {W : ℝ} (hh : 3 ≤ h) (hW : 0 < W)
    (lane : Fin n → Fin 3) (pos : Fin n → ℕ) (hp : ∀ u, pos u ≤ h)
    (hu : StretchRails.InteriorUnique h lane pos) :
    Function.Injective (site h W lane pos) := by
  intro u v huv
  have hpoint := point_inj hW huv
  apply coordinate_injective hh pos lane hp hu
  exact Prod.ext hpoint.1 hpoint.2

/-- Each scaled site coordinate is an integer in a fixed square. -/
theorem site_grid {n h W : ℕ} (hW : 2 * W ≤ n) (hh : h ≤ n)
    (lane : Fin n → Fin 3) (pos : Fin n → ℕ) (hp : ∀ u, pos u ≤ h)
    (u : Fin n) (j : Fin 2) :
    ∃ a : ℕ, a ≤ (n + 1) ^ 2 ∧
      ((n : ℝ) + 1) * site h (W : ℝ) lane pos u j = a := by
  fin_cases j
  · by_cases hb : pos u = 0 ∨ pos u = h
    · refine ⟨(n + 1) * pos u + u.val, ?_, ?_⟩
      · have hpos : pos u ≤ n := (hp u).trans hh
        have huval : u.val < n := u.isLt
        nlinarith
      · simp only [site, point, WithLp.equiv_symm_pi_apply, Matrix.cons_val_zero,
          off, if_pos hb, Nat.cast_add, Nat.cast_mul]
        field_simp
        ring
    · refine ⟨(n + 1) * pos u, ?_, ?_⟩
      · have hpos : pos u ≤ n := (hp u).trans hh
        nlinarith
      · simp [site, point, off, hb]
  · refine ⟨(n + 1) * W * (lane u).val, ?_, ?_⟩
    · have hlane : (lane u).val ≤ 2 := Nat.le_of_lt_succ (lane u).isLt
      have hwlane : W * (lane u).val ≤ n := by
        calc
          W * (lane u).val ≤ W * 2 := Nat.mul_le_mul_left W hlane
          _ = 2 * W := by omega
          _ ≤ n := hW
      nlinarith [Nat.mul_le_mul_left (n + 1) hwlane]
    · simp [site, point]
      ring

/-- The offset moves a site by at most its offset value. -/
theorem dist_site_le_off {n h : ℕ} {W : ℝ} (hW : 0 ≤ W)
    (lane : Fin n → Fin 3) (pos : Fin n → ℕ) (u : Fin n) :
    dist (point W (lane u) (pos u : ℝ)) (site h W lane pos u) ≤ off h pos u := by
  have hupper := upper hW (lane u) (lane u) (pos u : ℝ)
    ((pos u : ℝ) + off h pos u)
  simpa only [site, if_pos rfl, if_true, add_zero, sub_add_cancel_left, abs_neg,
    abs_of_nonneg (off_nonneg pos u)] using hupper

#print axioms site_injective
#print axioms site_grid
#print axioms dist_site_le_off

end StripGap
