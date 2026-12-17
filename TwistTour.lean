import TwistMetric
import ValidClosure

/-!
# Exact optima on the twisted prism

Two edges of length two connect paths through the two pentagons.
The cut with denominator three proves optimality.
-/

namespace TwistedPrism
open Finset FractionalCuts HalfCuts TSPRealTours
noncomputable section

def route : List (Fin 18) := [7,5,4,6,8,12,10,13,11,9,16,14,17,15,1,3,2]

theorem tour : IsTour 0 route := by unfold IsTour; decide +kernel

theorem tour_price : pathCost cost 0 route 0 = 20 := by
  simp only [route,pathCost,cost,← Nat.cast_add]
  norm_cast

theorem exact_optima :
    IsLeast {p : ℝ | ∃ r l, IsTour r l ∧ pathCost cost r l r = p} 20 ∧
    IsLeast {p : ℝ | ∃ x, FirstClosure x ∧ objective cost x = p} 20 ∧
    IsLeast {p : ℝ | ∃ x, SubtourFeasible x ∧ Denominator 3 x ∧ objective cost x = p} 20 := by
  have hs := metric.2.2.1
  obtain ⟨x,hx,hc⟩ := tour_closure (by decide) tour
  have he := (hc cost hs).trans tour_price
  have hl {z : Fin 18 → Fin 18 → ℝ} (hz : FirstClosure z) : 20 ≤ objective cost z :=
    closure_bound hz.1 (hz.denominator (by decide))
  refine ⟨⟨⟨_,_,tour,tour_price⟩,?_⟩,⟨⟨_,hx,he⟩,?_⟩,⟨_,hx.1,hx.denominator (by decide),he⟩,?_⟩
  · rintro _ ⟨r,l,ht,rfl⟩
    obtain ⟨z,hz,hp⟩ := tour_closure (by decide) ht
    rw [← hp cost hs]
    exact hl hz
  · rintro _ ⟨z,hz,rfl⟩
    exact hl hz
  · rintro _ ⟨z,hz,hd,rfl⟩
    exact closure_bound hz hd

#print axioms tour_price
#print axioms exact_optima
end
end TwistedPrism
