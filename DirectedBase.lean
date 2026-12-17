import Mathlib.Tactic

/-!
The variation counts all edges with different colors at their endpoints.
The flux is the weight out of the side with color `true` minus the weight into it.
-/

namespace DirectedGap

variable {V E : Type} [Fintype E]

/-- The total weight across a cut. -/
def variation (g : E → V × V) (w : E → ℕ) (x : V → Bool) : ℕ :=
  ∑ f, if x (g f).1 ≠ x (g f).2 then w f else 0

/-- The net weight out of a cut. -/
def flux (g : E → V × V) (w : E → ℕ) (x : V → Bool) : ℤ :=
  ∑ f, (w f : ℤ) * ((if x (g f).1 then 1 else 0) - (if x (g f).2 then 1 else 0))

/-- Each nonconstant cut has equal positive weight in the two directions. -/
def Spanning (g : E → V × V) (w : E → ℕ) : Prop :=
  (∀ x, flux g w x = 0) ∧ (∀ x, (∃ u v, x u ≠ x v) → 2 ≤ variation g w x)

end DirectedGap
