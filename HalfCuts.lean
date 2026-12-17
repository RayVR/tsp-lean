import TripleWeights

/-!
# Half-integral Chvátal–Gomory inequalities

Count the selected degree equations with h. Count the equation for
the total number of edges with b. A set S contributes the row
`x(E(S)) ≤ |S| - 1`. The sum of the slacks and the mass on odd
coefficients must be one or more when the right side is odd.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section

variable {V : Type} [DecidableEq V]

def inside (S : Finset V) (a b : V) : ℕ := if a ∈ S ∧ b ∈ S then 1 else 0

def major (S : Finset V) (v a b : V) : ℝ :=
  if (v ∈ S ∧ a ∈ S) ∨ (v ∈ S ∧ b ∈ S) ∨ (a ∈ S ∧ b ∈ S) then 1 else 0

def coeff (L : List (Finset V)) (h : V → ℕ) (b : ℕ) (a d : V) : ℕ :=
  b + h a + h d + (L.map fun S => inside S a d).sum

def penalty (L : List (Finset V)) (h : V → ℕ) (b : ℕ) (a d : V) : ℝ :=
  ((coeff L h b a d % 2 : ℕ) : ℝ)

variable [Fintype V]

def large (S : Finset V) : Prop := 2 ≤ S.card ∧ 2 ≤ Sᶜ.card

def rhs (L : List (Finset V)) (h : V → ℕ) (b : ℕ) : ℕ :=
  b * Fintype.card V + 2 * (∑ v, h v) + (L.map fun S => S.card - 1).sum

def slack (x : V → V → ℝ) (S : Finset V) : ℝ := cutWeight x S / 2 - 1

def Feasible (x : V → V → ℝ) : Prop :=
  SubtourFeasible x ∧ ∀ (L : List (Finset V)) (h : V → ℕ) (b : ℕ),
    (∀ S ∈ L, large S) → Odd (rhs L h b) →
      1 ≤ (L.map (slack x)).sum + objective (penalty L h b) x

end
end HalfCuts
