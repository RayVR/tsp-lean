import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
The vertices in one part of a three-path graph are pairs `(v,i)`.
Each `v` indexes a clique. The involution pairs vertices in different cliques.
Its three fixed points are the ends of the three paths to the other part.
-/

namespace ThetaFrame
open Finset

variable {H I : Type} [DecidableEq H] [Fintype I] [DecidableEq I]

/-- The fixed points in the selected cliques. -/
def tips (σ : H × I → H × I) (A : Finset H) :=
  (A ×ˢ univ).filter fun x => σ x = x

/-- The two orientations of each internal pair. -/
def inside (σ : H × I → H × I) (A : Finset H) :=
  (A ×ˢ univ).filter fun x => σ x ≠ x ∧ (σ x).1 ∈ A

/-- The orientation from a selected clique to a clique in the complement. -/
def outside (σ : H × I → H × I) (A : Finset H) :=
  (A ×ˢ univ).filter fun x => (σ x).1 ∉ A

variable [Fintype H]

/-- Large cuts and two incidence bounds for small sets of cliques. -/
structure Wide (B : ℕ) (σ : H × I → H × I) : Prop where
  inv : Function.Involutive σ
  proper : ∀ x, (σ x).1 = x.1 → σ x = x
  three : (tips σ univ).card = 3
  large : ∀ A : Finset H, A.Nonempty → A ≠ univ →
    2*B+4 ≤ (outside σ A).card
  small : ∀ A : Finset H, A.Nonempty → A.card ≤ B →
    (inside σ A).card + 2 ≤ 2*A.card ∧
    (inside σ A).card + 2*(tips σ A).card ≤ 2*A.card

/-- The oriented fixed pairs across a cut in one part. -/
def changes (σ : H × I → H × I) (f : H × I → Bool) :=
  univ.filter fun x => f x ≠ f (σ x)

/-- The rail ends of color different from `b`. -/
def oddTips (σ : H × I → H × I) (f : H × I → Bool) (b : Bool) :=
  (tips σ univ).filter fun x => f x ≠ b

end ThetaFrame
