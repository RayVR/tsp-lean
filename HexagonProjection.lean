import HexagonCost
import HexagonFeasible
import CubicSlots
import UniformWalkLift

/-!
# Cost projection from the hexagon point

The one-third hexagon point and the cubic graph point have the same cost for each lifted symmetric function.
Thus, each walk budget on the hexagon point gives the same walk budget on the cubic graph.
-/

namespace Hexagon

open Finset RailBridge RailBridge.Subdivision

/-- A walk budget on the one-third hexagon point gives the same walk budget on the cubic graph. -/
theorem Wiring.project {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (w : Wiring V E)
    (hc : ∀ f : V → Bool, PathSubtour.Nonconstant f → 3 ≤ boundary w.ends f)
    {k : ℕ} (hw : WalkBudget (w.point (1/3)) k) :
    WalkBudget (graphPoint 3 w.ends) k := by
  refine RailBridge.Join.walk_contract_of_cost
    (graphPoint_feasible 3 (by decide) w.ends w.distinct w.regular hc)
    (w.feasible hc (1/3) (by norm_num) (by norm_num))
    (Prod.fst : City V → V)
    (fun u => ⟨(u, 0, false), rfl⟩)
    ?_ hw
  intro c hsym hdiag
  have h1 := w.cost 1 (fun i j => c i.1 j.1) (fun i j => hsym i.1 j.1)
  have h2 := graphPoint_cost 3 w.ends c hsym
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool,
    Wiring.link, Wiring.tip, cap, hdiag, mul_zero, sum_const_zero, zero_add] at h1
  simp only [Wiring.ends] at h2
  norm_num at h1 h2
  simp only [← two_mul, ← mul_sum] at h1
  linarith

#print axioms Wiring.project

end Hexagon
