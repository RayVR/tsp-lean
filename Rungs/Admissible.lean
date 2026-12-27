import Rungs.Piece
import Rungs.Point

/-!
# Subtour points after all joins
-/

namespace RailBridge.Rungs
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

variable {V E H : Type} [Fintype E] [Fintype H]
    {g : E → V × V} {a : H → Pin → V} {n : E → ℕ}
variable [Fintype V] [DecidableEq V]

open FractionalCuts

omit [Fintype E] [Fintype H] [Fintype V] [DecidableEq V] in
theorem pin_degree (b : Pin → V) (t : 𝔽) (f : V → ℕ) :
    (∑ i, (f (track b t i).1 + f (track b t i).2)) = ∑ p, f (b p) := by
  simp only [track]
  rw [sum_add_distrib,Fintype.sum_prod_type,Fintype.sum_bool,add_comm]
  exact congrArg (· + _) (Equiv.sum_comp (Equiv.addRight t) (fun i => f (b (true,i))))

omit [DecidableEq V] in
theorem Piece.regular (h : Piece g n a) (t : H → 𝔽) (f : V → ℕ) :
    (∑ e, (f (close g a t e).1 + f (close g a t e).2)) = 4 * ∑ v, f v := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [close,pin_degree]
  exact h.degrees f

theorem Piece.point (h : Piece g n a) (t : H → 𝔽) :
    SubtourFeasible (graphPoint 4 (close g a t)) ∧
    ∀ i j, ∃ m : ℕ, 2 * graphPoint 4 (close g a t) i j = (m : ℝ) := by
  refine ⟨graphPoint_feasible 4 (by decide) _ ?_ (h.regular t)
    (h.rule.cut h.cap t (h.regular t)),graph_point_half _⟩
  rintro (e|⟨i,j⟩)
  · exact h.loops e
  exact h.separate i j (j+t i)

#print axioms Piece.point

end
end RailBridge.Rungs
