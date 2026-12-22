import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

namespace CycleMidpoint

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `ConnectedAway g D` states that `g` is connected after deletion of `D`. -/
def ConnectedAway (g : V → V → Prop) (D : Finset V) : Prop :=
  ∀ f : V → Bool,
    (∀ u ∉ D, ∀ v ∉ D, g u v → f u = f v) →
      ∀ u ∉ D, ∀ v ∉ D, f u = f v

/-- `ThreeConnected g` states that deletion of at most two vertices preserves connectivity. -/
def ThreeConnected (g : V → V → Prop) : Prop :=
  ∀ D : Finset V, D.card ≤ 2 → ConnectedAway g D

/-- `TwoConnected g` states that deletion of at most one vertex preserves connectivity. -/
def TwoConnected (g : V → V → Prop) : Prop :=
  ∀ D : Finset V, D.card ≤ 1 → ConnectedAway g D

/-- A contractible edge remains connected after deletion of its ends and one more vertex. -/
def Contractible (g : V → V → Prop) (x y : V) : Prop :=
  g x y ∧ ∀ z : V, ConnectedAway g {x, y, z}

/-- `Clique g S` states that each distinct pair in `S` is adjacent. -/
def Clique (g : V → V → Prop) (S : Finset V) : Prop :=
  ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → u ≠ v → g u v

end CycleMidpoint
