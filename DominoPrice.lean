import FiberTurns

/-!
# Domino parity from partitions into three sets

A domino has two nonempty parts and a nonempty exterior.
Its price is one on pairs in different cells. A handle adds
a unit if the total price and the handle cut have different parities.
-/

namespace Domino
open Finset FractionalCuts
noncomputable section

variable {V J : Type}

/-- A unit charge on a change of label. -/
def step {A : Type} [DecidableEq A] (f : V → A) (u v : V) : ℕ :=
  if f u = f v then 0 else 1

def count (s : Finset J) (P : J → V → Fin 3) (u v : V) : ℕ :=
  ∑ i ∈ s, step (P i) u v

def extra (s : Finset J) (P : J → V → Fin 3) (H : V → ℕ) (u v : V) : ℝ :=
  ((count s P u v + H u + H v) % 2 : ℕ)

def price (s : Finset J) (P : J → V → Fin 3) (H : V → ℕ) (u v : V) : ℝ :=
  (count s P u v : ℝ) + extra s P H u v

def rainbow (f : V → Fin 3) (u v w : V) : Prop :=
  f u ≠ f v ∧ f u ≠ f w ∧ f v ≠ f w

/-- At most one partition separates a given triple into three cells. -/
def Separate (s : Finset J) (P : J → V → Fin 3) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ u v w, rainbow (P i) u v w → ¬ rainbow (P j) u v w

/-- All domino parity inequalities, with no restriction on overlaps. -/
def Feasible [Fintype V] [DecidableEq V] (x : V → V → ℝ) : Prop :=
  SubtourFeasible x ∧ ∀ {I : Type} (s : Finset I) (P : I → V → Fin 3) (H : V → ℕ),
    (∀ i ∈ s, Function.Surjective (P i)) → Odd s.card →
      3 * (s.card : ℝ) + 1 ≤ objective (price s P H) x

end
end Domino
