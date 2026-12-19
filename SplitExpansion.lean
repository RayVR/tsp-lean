import RailContraction
import RailMatchingWalk
import RailSplitNecessary

/-!
# A split criterion for long paths

Shorten each path to k + 1 steps. The cap incidence condition follows from
a common step on each shortened path. The converse permits any positive lengths.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {k : ℕ}
  {R : Equiv.Perm (I × Bool)} {L : I → ℕ} {r : VarCity L} {x : VarCity L → VarCity L → ℝ}

/-- This criterion permits independent lengths and any cap cycles of length at least three. -/
theorem walk_budget_iff_split (hk : 0 < k) (hL : ∀ i, k < L i)
    (hR : ∀ p, p.1 ≠ (R p).1) (hsep : ∀ p, R (R p) ≠ p)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : I × Bool => g p.1 ≠ g (R p).1).card)
    (hx : SubtourFeasible x) (hv : VarValue r R x) :
    WalkBudget x k ↔ LineCore.SplitCover R k := by
  constructor
  · intro hw
    obtain ⟨y,hy,hyv⟩ := uniform_rail_point (n := k + 1) (by omega)
      (contractCity r) R hR h4
    exact split_cover_of_walk_budget (by omega) (by omega) hR hsep hy hyv
      (walkBudget_contract (n := k + 1) hL hx hv hy hyv hw)
  exact walk_budget_of_split (varRails_cover L)
    (by intro i; rw [varRails_length]; have := hL i; omega) hR hx hv

end RailBridge.Subdivision
