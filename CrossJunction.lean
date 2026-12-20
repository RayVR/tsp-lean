import JunctionRegular

/-!
# Two copies with opposite boundary choices

Replace the two edges from port zero to port nine in each copy.
Each copy has a double edge from port zero to the first new vertex.
A double edge joins port nine to the second new vertex.
-/

namespace RailJunction

open Finset RailBridge

abbrev City := (Bool × V) ⊕ Bool
abbrev Link := (Bool × E) ⊕ Bool × Bool

def gate (c : Bool) : E := Sum.inr (Sum.inl 0,c)

def isGate (e : E) : Bool := decide (e = gate false ∨ e = gate true)

def liftV (b : Bool) (v : V) : City := Sum.inl (b,v)

def liftE (b : Bool) (e : E) : Link := Sum.inl (b,e)

def cross : Link → City × City
  | Sum.inl (b,e) => if isGate e then (liftV b 0, Sum.inr false)
                     else (liftV b (ends e).1, liftV b (ends e).2)
  | Sum.inr (b,_) => (liftV b 9, Sum.inr true)

def Cover (A : Finset Link) : Prop :=
  ∀ v, ∃! e, e ∈ A ∧ ((cross e).1 = v ∨ (cross e).2 = v)

def region (A : Finset Link) (b : Bool) : Finset E :=
  letI : DecidableEq Link := inferInstance
  univ.filter fun e => liftE b e ∈ A

@[simp] theorem mem_region {A : Finset Link} {b e} : e ∈ region A b ↔ liftE b e ∈ A := by
  simp [region]

theorem gate_ends {e : E} (he : isGate e = true) : ends e = (0,9) := by
  simp only [isGate, decide_eq_true_eq] at he
  rcases he with rfl | rfl <;> rfl

end RailJunction
