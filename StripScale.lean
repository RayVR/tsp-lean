import StripGrid
import SupportCharge

/-!
The grid coordinates are natural numbers with a quadratic upper bound.
The scale factor is the same for a fractional matrix and a path.
-/

namespace StripGap
open Finset TSPRealTours StandardSA

variable {n : ℕ}

/-- The distance between distinct grid points is no less than one. -/
theorem grid_lower {f : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hi : Function.Injective f)
    (hg : ∀ v j, ∃ a : ℕ, a ≤ (n+1)^2 ∧ f v j = a)
    (u v : Fin n) (hne : u ≠ v) : 1 ≤ dist (f u) (f v) := by
  obtain ⟨j,hj⟩ : ∃ j, f u j ≠ f v j := by
    by_contra! h
    exact hne (hi (by ext j; exact h j))
  obtain ⟨a,_,ha⟩ := hg u j
  obtain ⟨b,_,hb⟩ := hg v j
  refine le_trans ?_ (PiLp.dist_apply_le (f u) (f v) j)
  rw [Real.dist_eq,ha,hb]
  have hab : a ≠ b := by rintro rfl; exact hj (ha.trans hb.symm)
  rw [← ThetaMetric.natDist_cast]
  exact_mod_cast (show 1 ≤ Nat.dist a b by unfold Nat.dist; omega)

/-- The integer sites use the same rows and have the same ratio of costs. -/
theorem scaled {h W : ℕ} (hh : 3 ≤ h) (hw : 0 < W) (hw' : 2*W ≤ n) (hn : h ≤ n)
    (l : Fin n → Fin 3) (p : Fin n → ℕ) (hp : ∀ v, p v ≤ h)
    (hu : StretchRails.InteriorUnique h l p) :
    let S := site h (W:ℝ) l p
    let f := fun v => ((n:ℝ)+1) • S v
    let D := fun u v => dist (S u) (S v)
    let C := fun u v => dist (f u) (f v)
    Function.Injective f ∧ (∀ v j, ∃ a : ℕ, a ≤ (n+1)^2 ∧ f v j = a) ∧
      (∀ v, f v 1 = ((n:ℝ)+1) * (W:ℝ) * (l v).val) ∧
      (∀ u v, u ≠ v → 1 ≤ C u v) ∧
      (∀ x, objective C x = ((n:ℝ)+1)*objective D x) ∧
      (∀ a xs z, pathCost C a xs z = ((n:ℝ)+1)*pathCost D a xs z) := by
  intro S f D C
  have hn' : 0 < (n:ℝ)+1 := by positivity
  have he (u v) : C u v = ((n:ℝ)+1)*D u v := by
    rw [show C u v = _ from dist_smul₀ ((n:ℝ)+1) (S u) (S v),Real.norm_of_nonneg hn'.le]
  have hi : Function.Injective f := by
    intro u v huv
    have h0 : C u v = 0 := dist_eq_zero.mpr huv
    rw [he] at h0
    apply site_injective hh (Nat.cast_pos.mpr hw : (0:ℝ) < W) l p hp hu
    exact dist_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hn'.ne')
  have hg (v j) : ∃ a : ℕ, a ≤ (n+1)^2 ∧ f v j = a :=
    site_grid hw' hn l p hp v j
  refine ⟨hi,hg,?_,grid_lower hi hg,?_,?_⟩
  · intro v
    simp [f,S,site,point,mul_assoc]
  · intro x
    unfold objective
    simp_rw [he,mul_assoc,← mul_sum]
    ring
  · intro a xs z
    rw [show C = fun u v => ((n:ℝ)+1)*D u v from funext fun u => funext (he u)]
    exact pathCost_const_mul _ _ _ _ _

#print axioms scaled

end StripGap
