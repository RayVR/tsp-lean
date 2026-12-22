import TwoLive

/-!
# Three ports at each vertex of a cubic graph

The port order fixes the incidence map. Each edge has two ends.
A matching leaves two open ports at each vertex. A bit at each vertex
selects which color can use a matching edge to join two cycles.
-/

namespace RailBridge.Branch
open Finset
noncomputable section

variable {B E : Type} [Fintype B] [Fintype E] [DecidableEq E]

variable (d : B × Fin 3 ≃ E × Bool)

def cable (e : E) : B × B :=
  ((d.symm (e,false)).1,(d.symm (e,true)).1)

def Distinct : Prop :=
  ∀ b : B, Function.Injective (fun j : Fin 3 => (d (b,j)).1)

def ThreeCuts : Prop :=
  ∀ z : B → Bool, PathSubtour.Nonconstant z →
    3 ≤ (univ.filter fun e => z (cable d e).1 ≠ z (cable d e).2).card

structure Frame (s : Option E) (k : ℕ) where
  pos : 0 < k
  M : Fin (3*k) → Finset E
  sign : Fin (3*k) → B → Bool
  index : Fin (3*k) → B → Fin 3
  unique : ∀ i b j, (d (b,j)).1 ∈ M i ↔ j = index i b
  count : ∀ e, (univ.filter fun i => e ∈ M i).card = k
  equal : ∀ i e, e ∈ M i →
    (sign i (cable d e).1 = sign i (cable d e).2 ↔ some e ≠ s)
  join : ∀ i c, Connected (cable d)
    ((M i)ᶜ ∪ ((M i).filter fun e => some e ≠ s ∧ sign i (cable d e).1 = c))

abbrev Menu := Fin 3 × Bool × Bool

/-- An independent bit for each cable and one more bit for a selected cable. -/
abbrev Toss (E : Type) := Bool × (E → Bool)

end
end RailBridge.Branch
