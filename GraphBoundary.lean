import PathSubtour

/-!
# The number of edges across a Boolean cut
-/

namespace RailBridge

open Finset

/-- The indicator that the two colors are different. -/
def jump (x y : Bool) : ℕ := if x = y then 0 else 1

/-- The number of edges that cross a Boolean cut. -/
def boundary {V E : Type} [Fintype E] (ends : E → V × V)
    (f : V → Bool) : ℕ :=
  ∑ e, jump (f (ends e).1) (f (ends e).2)

end RailBridge
