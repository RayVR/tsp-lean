import PriceSplice
import ParityBudget

/-!
# The cost of a boundary pattern

A row uses each edge of X once and each edge of F twice.
A child receives the charge for the pattern at its vertex.
The parent pays this charge in its own inequality.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {r x y : V} {M : V → Finset E} {A : Finset V}


/-- An empty boundary costs three units. A pair costs zero and all four cost two. -/
def portCharge (k : ℕ) : ℕ := if k = 2 then 0 else if k = 4 then 2 else 3

/-- The choice of a row can depend on all the prices at the other vertices. -/
def ChargedWalks (g : E → V × V) (r : V) (w : E → ℝ) (b : ℝ) : Prop :=
  ∀ p : V → ℝ, (∀ v, 0 ≤ p v) → p r = 0 →
    ∀ P : Finset E, P ⊆ star g r → Even P.card →
    ∃ X F : Finset E, (∀ e ∈ X ∪ F, (g e).1 ≠ (g e).2) ∧
      EvenState g X ∧ X ∩ star g r = P ∧ Disjoint F (star g r) ∧ Away g r (X ∪ F) ∧
      3 * ((∑ e ∈ X, w e) + 2 * ∑ e ∈ F, w e) + b +
        ∑ v, p v * (portCharge (X ∩ star g v).card : ℝ) ≤
      2 * (∑ e, w e) + b * (portCharge P.card : ℝ) + ∑ v, p v

end
end RailBridge.Paired
