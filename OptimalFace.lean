import TourHull
import CutObjectives

/-!
# The optimal face of the tour hull

A convex combination reaches a common lower bound only on the minimizing face.
-/

namespace TourHull

open Finset FractionalCuts CutObjectives

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private theorem objective_combo (c x y : V → V → ℝ) (a b : ℝ) :
    objective c (a • x + b • y) =
      a * objective c x + b * objective c y := by
  rw [objective_comm]
  change objective (fun i j => a * x i j + b * y i j) c = _
  rw [objective_add, objective_mul, objective_mul, objective_comm x, objective_comm y]

/-- A point of the tour hull at the common lower bound belongs to the minimizing face. -/
theorem mem_optimal_face {r : V} {mu : V → V → ℝ}
    (hmu : mu ∈ convexHull ℝ (points r)) (c : V → V → ℝ) (t : ℝ)
    (hlower : ∀ z ∈ points r, t ≤ objective c z)
    (hupper : objective c mu ≤ t) :
    objective c mu = t ∧
      mu ∈ convexHull ℝ {z | z ∈ points r ∧ objective c z = t} := by
  let H := convexHull ℝ {z | z ∈ points r ∧ objective c z = t}
  let K := {z : V → V → ℝ |
    t ≤ objective c z ∧ (objective c z = t → z ∈ H)}
  have hsub : points r ⊆ K := by
    intro z hz
    refine ⟨hlower z hz, fun heq => ?_⟩
    exact subset_convexHull ℝ _ ⟨hz, heq⟩
  have hconv : Convex ℝ K := by
    intro x hx y hy a b ha hb hab
    have hvalue := objective_combo c x y a b
    constructor
    · rw [hvalue]
      calc
        t = a * t + b * t := by rw [← add_mul, hab, one_mul]
        _ ≤ a * objective c x + b * objective c y :=
          add_le_add (mul_le_mul_of_nonneg_left hx.1 ha)
            (mul_le_mul_of_nonneg_left hy.1 hb)
    · intro heq
      rcases ha.eq_or_lt with rfl | ha
      · rw [zero_add] at hab
        subst b
        simpa using hy.2 (by simpa using heq)
      rcases hb.eq_or_lt with rfl | hb
      · rw [add_zero] at hab
        subst a
        simpa using hx.2 (by simpa using heq)
      rw [hvalue] at heq
      have hsumzero :
          a * (objective c x - t) + b * (objective c y - t) = 0 := by
        calc
          _ = a * objective c x + b * objective c y - (a + b) * t := by ring
          _ = 0 := by rw [heq, hab]; ring
      have hx0 : objective c x = t := by
        nlinarith only [hx.1, hy.1, ha, hb, hsumzero]
      have hy0 : objective c y = t := by
        nlinarith only [hx.1, hy.1, ha, hb, hsumzero]
      exact convex_convexHull ℝ _ (hx.2 hx0) (hy.2 hy0) ha.le hb.le hab
  have hmK : mu ∈ K := convexHull_min hsub hconv hmu
  have heq : objective c mu = t := le_antisymm hupper hmK.1
  exact ⟨heq, hmK.2 heq⟩

#print axioms mem_optimal_face

end

end TourHull
