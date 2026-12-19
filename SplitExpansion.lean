import RailMatchingWalk
import RailSplitNecessary

/-!
# A split criterion for long paths

Each path has its own quota. The expansion applies to all positive lengths.
-/

namespace RailBridge.Subdivision

open FractionalCuts

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}
  {R : Equiv.Perm (I × Bool)} {L : I → ℕ} {r : VarCity L} {x : VarCity L → VarCity L → ℝ}

/-- Cap cycles can have length two. Each parallel edge has its own capacity. -/
theorem walk_budget_iff_split (hL : ∀ i, k < L i)
    (hR : ∀ p, p.1 ≠ (R p).1)
    (hx : SubtourFeasible x) (hv : VarValue r R x) :
    WalkBudget x k ↔ LineCore.SplitCover R k := by
  constructor
  · intro hw
    exact ((walk_budget_iff_ports (fun i => by have := hL i; omega) hR hx hv).mp hw).split_of_long hR hL
  exact walk_budget_of_split (varRails_cover L)
    (by intro i; rw [varRails_length]; have := hL i; omega) hR hx hv

end RailBridge.Subdivision
