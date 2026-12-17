import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic

/-!
Three terminals and an arbitrary number of pairs form a partial matching problem.
Each free chain has length `q i` in selected edges.
The signed coefficients give one deletion identity for each type of free endpoint.
-/

namespace ChainMass
open Finset

/-- The coefficient of a product of `j` lengths in a system of `n` free chains. -/
noncomputable def coeff (n j : ℕ) : ℝ :=
  (-1 : ℝ)^j * (∏ i ∈ range j, (2*(i : ℝ)+1)) *
    ∏ i ∈ range (n-j), (2*((i : ℝ)+1))

/-- The weight of a family of free chains. -/
noncomputable def mass {A : Type} (s : Finset A) (q : A → ℕ) : ℝ :=
  ∑ u ∈ s.powerset, coeff s.card u.card * ∏ i ∈ u, (q i : ℝ)

/-- A pair of chains becomes one chain at index `j` after use of a new edge. -/
def merge {A : Type} [DecidableEq A] (q : A → ℕ) (i j : A) : A → ℕ :=
  Function.update q j (q i + q j + 1)

end ChainMass
