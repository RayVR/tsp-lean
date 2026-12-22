import FrameBits

/-!
# A choice of colors at the shared vertices

A point has two arms in each of two blocks. On an unmatched edge the arms
in a block have opposite colors. A second bit sets the relation of the two blocks.
-/
namespace RailBridge.Branch
open Finset
noncomputable section

abbrev Socket := Bool × Bool

def phase (u v : Socket) : Bool := !(u.2 ^^ v.2)

variable {B E : Type} [Fintype B] [Fintype E] [DecidableEq E]
  {d : B × Fin 3 ≃ E × Bool} {s : Option E} {k : ℕ}

/-- The first bit selects an end. The second selects an arm at the end. -/
def sideBit (F : Frame d s k) (z : E → Bool) (x : Draw E k)
    (e : E) (u : Socket) : Bool :=
  if e ∈ F.M x.1 then F.sign x.1 (d.symm (e,u.1)).1
  else (x.2.2 e ^^ (u.1 && (if some e = s then x.2.1 else z e))) ^^ u.2

end
end RailBridge.Branch
