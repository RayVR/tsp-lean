import DoubleBlocks
import CellDirection
import TripleTour
import DirectedCharge

/-!
# Permitted arcs for two complementary copies

The relation keeps each copy's parity graph. It also permits links between
terminal vertices in different copies.
-/

namespace DoubleOrder

open Finset TSPRealTours XorExpansion XorTour Node

noncomputable section

variable {n : ℕ}

/-- An arc stays in one parity copy or joins two distinct terminals. -/
def allowed (P : Ports n) (b : Eqn n → Bool) (u v : Point n) : Prop :=
  (u.1 = v.1 ∧ Arc P (flip u.1 b) u.2 v.2) ∨
    (u ≠ v ∧ (∃ B t, u.2 = terminal B t) ∧ ∃ B t, v.2 = terminal B t)

/-- The permitted relation has no loops. -/
theorem allowed_loopless (P : Ports n) (b : Eqn n → Bool) (u : Point n) :
    ¬allowed P b u u := by
  rintro (⟨_, h⟩ | ⟨h, _⟩)
  · exact arc_loopless P (flip u.1 b) u.2 h
  · exact h rfl

#print axioms allowed_loopless

end

end DoubleOrder
