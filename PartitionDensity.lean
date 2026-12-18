import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Image

/-!
# The number of repairs for each available edge

The fibers of a map give the blocks of a partition.
A tree on the blocks uses one edge less than the number of blocks.
-/

namespace RailBridge

open Finset

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]

noncomputable def density (ends : E → I × I) (g : I → I) : ℝ :=
  (((univ.image g).card - 1 : ℕ) : ℝ) /
    ((univ.filter fun e => g (ends e).1 ≠ g (ends e).2).card : ℝ)

end RailBridge
