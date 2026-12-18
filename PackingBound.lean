import TripleCounts
import TripleProjection

/-!
# A tour bound from the hull of the triple projections

The premise concerns only the projected edge table.
The bound applies to all symmetric metrics on the vertex set.
-/

namespace FractionalCuts
open Finset TourHull CutObjectives TSPRealTours
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {r : V}

/-- One tour in the convex hull has cost at most the average. -/
theorem tour_at_most_average {y : V → V → ℝ}
    (hy : y ∈ convexHull ℝ (points r)) (c : V → V → ℝ)
    (hs : ∀ a b, c a b = c b a) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ objective c y := by
  by_contra! h
  let H := {z | objective c y < objective c z}
  have hsub : points r ⊆ H := by
    rintro z ⟨_,_,l,ht,hz⟩
    exact (h l ht).trans_eq (hz c hs).symm
  have hc : Convex ℝ H := by
    intro z hz w hw a b ha hb hab
    change objective c y < objective c z at hz
    change objective c y < objective c w at hw
    change objective c y < objective c (a • z + b • w)
    have he : objective c (a • z + b • w) = a * objective c z + b * objective c w := by
      rw [objective_comm]
      change objective (fun i j => a * z i j + b * w i j) c = _
      rw [objective_add,objective_mul,objective_mul,objective_comm z,objective_comm w]
    rw [he]
    have hv : objective c y = a * objective c y + b * objective c y := by
      rw [← add_mul,hab,one_mul]
    conv => lhs; rw [hv]
    rcases ha.eq_or_lt with h0 | ha'
    · have hb' : 0 < b := by linarith
      exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hz.le ha)
        (mul_lt_mul_of_pos_left hw hb')
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hz ha')
      (mul_le_mul_of_nonneg_left hw.le hb)
  exact (lt_irrefl (objective c y)) (convexHull_min hsub hc hy)

/-- A hull inclusion for the triple family gives the bound on each real
subtour point, with an arbitrary anchor. -/
theorem four_thirds_of_triple_hull (hn : 3 ≤ Fintype.card V)
    (h : ∀ U : V → V → V → ℝ, TripleWeights U → used U ∈ convexHull ℝ (points r))
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (c : V → V → ℝ) (hs : ∀ a b, c a b = c b a)
    (ht : ∀ a b d, c a d ≤ c a b + c b d) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4/3 * objective c x := by
  obtain ⟨U,hu,hcost⟩ := triple_projection hx hn
  obtain ⟨l,hl,hc⟩ := tour_at_most_average (h U hu) c hs
  exact ⟨l,hl,hc.trans (hcost c hs ht)⟩

#print axioms four_thirds_of_triple_hull

end
end FractionalCuts
