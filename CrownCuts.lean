import Crown

/-!
# Cuts for the crown price

Each semicircle selects one end of each diameter. Its boundary moves
one step when the index increases by one.
-/

namespace Crown
open Finset FractionalCuts CutObjectives
noncomputable section

variable {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]

def semicircle (f : V → Cell k) (i : Fin (2*k)) : Finset V :=
  univ.filter fun v => decide ((f v).1 < i) = (f v).2

def diameter (a b : Cell k) : ℝ :=
  if a.1 = b.1 ∧ a.2 ≠ b.2 then 1 else 0

def different (a b : Cell k) : ℝ := if a.1 = b.1 then 0 else 1

end
end Crown
