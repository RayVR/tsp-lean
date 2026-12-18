import Mathlib.Analysis.Convex.Extreme
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Module

/-!
# Feasible directions at an extreme point
-/

namespace FractionalCuts
open Set Filter

/-- A line through an extreme point cannot stay in the set in the two opposite directions. -/
theorem extreme_direction_zero {E : Type} [AddCommGroup E] [Module ℝ E]
    {K : Set E} {x v : E} (hx : x ∈ extremePoints ℝ K)
    (h : ∀ᶠ ε : ℝ in nhds 0, x + ε • v ∈ K) : v = 0 := by
  have hn : Tendsto (fun ε : ℝ => -ε) (nhds 0) (nhds 0) := by
    simpa using (continuousAt_id.neg : ContinuousAt (fun ε : ℝ => -ε) 0).tendsto
  obtain ⟨ε,hε,hp,hm⟩ := (h.and (hn.eventually h)).exists_gt
  have hseg : x ∈ openSegment ℝ (x + ε • v) (x + (-ε) • v) := by
    rw [mem_openSegment_iff_div]
    refine ⟨1,1,one_pos,one_pos,?_⟩
    module
  have eq := (hx.2 hp hm hseg).1
  exact (smul_eq_zero.mp (add_eq_left.mp eq)).resolve_left hε.ne'

end FractionalCuts
