import BranchRows.SixGraph

namespace RailBridge.Branch

open Finset Paired
noncomputable section

variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {a : B × Hub ≃ E × Bool}

theorem graphSix_simple
    (hd : ∀ b : B, Function.Injective (fun v : Hub => (a (b, v)).1))
    (hc : ∀ f, PathSubtour.Nonconstant f → 6 ≤ boundary (baseSix a) f) :
    ∀ u v, u ≠ v →
      (star (graphSix a) u ∩ star (graphSix a) v).card ≤ 1 := by
  cases isEmpty_or_nonempty B
  · intro u
    exact isEmptyElim u.1
  · have hn : 4 ≤ Fintype.card (B × Hub) := by
      rw [Fintype.card_prod]
      have hHub : Fintype.card Hub = 6 := by decide
      rw [hHub]
      have hB : 0 < Fintype.card B := Fintype.card_pos
      omega
    exact (graphSix_six hd hc).simple (graphSix_quartic hd hc) hn

#print axioms graphSix_simple

end

end RailBridge.Branch
