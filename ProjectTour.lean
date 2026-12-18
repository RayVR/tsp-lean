import DirectedProjection
import TourHull

/-!
# Projection of tour points

A tour on a surjective expansion maps to a covering walk. Metric shortcuts
give one visit for each city without an increase in cost.
-/

namespace TourHull

open FractionalCuts TSPRealTours

noncomputable section

variable {V W : Type} [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W]

/-- The projection gives a tour with the same cost or a lower cost. -/
theorem project_point
    (hn : 3 ≤ Fintype.card V)
    (π : W → V) (hπ : Function.Surjective π) (R : W)
    (c : V → V → ℝ) (hcs : ∀ i j, c i j = c j i)
    (hct : ∀ i j k, c i k ≤ c i j + c j k)
    {z : W → W → ℝ} (hz : z ∈ points R) :
    ∃ y ∈ points (π R),
      objective c y ≤ objective (fun i j ↦ c (π i) (π j)) z := by
  obtain ⟨l, hl, hzl⟩ := hz.2.2
  obtain ⟨q, hq, hcost⟩ :=
    DirectedProjection.exists_shortcut_tour π hπ c hct hl
  obtain ⟨y, hy, hyq⟩ := mem_of_tour hn hq
  refine ⟨y, hy, ?_⟩
  rw [hyq c hcs]
  calc
    pathCost c (π R) q (π R) ≤
        pathCost (fun i j ↦ c (π i) (π j)) R l R := hcost
    _ = objective (fun i j ↦ c (π i) (π j)) z := by
      symm
      apply hzl
      intro i j
      exact hcs (π i) (π j)

#print axioms project_point

end

end TourHull
