import CubicFrame

/-!
# The two free bits of a block

The matching leaves two free ports. Each uses the bit of its own edge.
The bit at one end can also depend on the second coin and the matching.
-/
namespace RailBridge.Branch
open Finset
noncomputable section

variable {B E : Type} [Fintype B] [Fintype E] [DecidableEq E]
  {d : B × Fin 3 ≃ E × Bool} {s : Option E} {k : ℕ}

abbrev Draw (E : Type) (k : ℕ) := Fin (3*k) × Toss E

def mass (E : Type) [Fintype E] [DecidableEq E] (k : ℕ) (_ : Draw E k) : ℝ :=
  (Fintype.card (Draw E k) : ℝ)⁻¹

abbrev Bias (B : Type) (k : ℕ) := Fin (3*k) → Bool → B → Fin 3 → Bool

def pick (F : Frame d s k) (bias : Bias B k) (b : B) (x : Draw E k) : Menu :=
  let p := F.index x.1 b
  let bit := fun j => x.2.2 (d (b,j)).1 ^^ bias x.1 x.2.1 b j
  (p,bit (p+1),bit (p+2))

end
end RailBridge.Branch
