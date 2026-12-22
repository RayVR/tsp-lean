import CycleMidpoint.Connectivity

namespace CycleMidpoint
open Finset

variable {V : Type} [DecidableEq V]

def Stable (g : V → V → Prop) (a : V) : Prop :=
  ∀ (z : V) (f : V → Bool),
    (∀ u ∉ ({a,z} : Finset V), ∀ v ∉ ({a,z} : Finset V), g u v → f u = f v) →
    ∀ x y, g a x → g a y → x ≠ z → y ≠ z → f x = f y

def StablePair (g : V → V → Prop) (a b : V) : Prop :=
  ∀ (z : V) (f : V → Bool),
    (∀ u ∉ ({a,b,z} : Finset V), ∀ v ∉ ({a,b,z} : Finset V), g u v → f u = f v) →
    ∀ x ∉ ({a,b,z} : Finset V), ∀ y ∉ ({a,b,z} : Finset V),
      (g a x ∨ g b x) → (g a y ∨ g b y) → f x ≠ f y →
      g a x ∧ g b x ∧ g a y ∧ g b y ∧
      (∀ u, g a u ∨ g b u → u = a ∨ u = b ∨ u = x ∨ u = y)

end CycleMidpoint
