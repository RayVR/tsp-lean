import VariableOrder

/-!
# Input blocks and selector blocks in two complementary orders

The first copy uses the input assignment and the specified parity.
The second copy reverses all bits in the assignment and in the equations.
-/

namespace DoubleOrder
open XorTour XorExpansion
noncomputable section

variable {n : ℕ}
abbrev Group (n : ℕ) := Var n ⊕ Eqn n
abbrev Point (n : ℕ) := Bool × Node n

def flip {V : Type} (c : Bool) (x : V → Bool) (v : V) := c ^^ x v

def group : Block n → Group n
  | .inl v => .inl v
  | .inr (i,_) => .inr i

def block (P : Ports n) (b : Eqn n → Bool) (x : Var n → Bool) (z : Point n) :=
  (raw (place P (flip z.1 b) (flip z.1 x)) z.2).1

def groupAt (P : Ports n) (b : Eqn n → Bool) (x : Var n → Bool) (z : Point n) :=
  group (block P b x z)

end
end DoubleOrder
