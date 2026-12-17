import TurnCharge

/-!
# Clique trees with disjoint handles and disjoint teeth

Incidence means a nonempty intersection. The incidence graph is connected
if each binary label that agrees across each edge is constant.
A connected graph with one edge less than its vertex count is a tree.
-/

namespace FractionalCuts
open Finset CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The members of F that meet S. -/
def hits (F : Finset (Finset V)) (S : Finset V) : Finset (Finset V) :=
  F.filter fun A => (S ∩ A).Nonempty

/-- The union of the handles. -/
def covered (F : Finset (Finset V)) : Finset V := F.biUnion id

/-- The handle and tooth conditions for the clique tree inequality. -/
structure CliqueTree (F G : Finset (Finset V)) : Prop where
  handles : F.Nonempty
  disjointH : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B
  disjointT : ∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint A B
  outer : ∀ A ∈ G, (A ∩ (covered F)ᶜ).Nonempty
  meeting : ∀ A ∈ G, (hits F A).Nonempty
  degree : ∀ H ∈ F, 3 ≤ (hits G H).card ∧ Odd (hits G H).card
  size : (∑ H ∈ F, (hits G H).card) + 1 = F.card + G.card
  connected : ∀ f g : Finset V → Bool,
    (∀ H ∈ F, ∀ A ∈ G, (H ∩ A).Nonempty → f H = g A) →
    ∀ H ∈ F, ∀ A ∈ G, f H = g A

/-- Local turn in a tooth A. -/
def insideTurn (H A : Finset V) (v a b : V) : ℝ :=
  if v ∈ A ∧ a ∈ A ∧ b ∈ A then turn H v a b else 0

/-- Two times the indicator of an edge in A between two different handles. -/
def excess (F : Finset (Finset V)) (A : Finset V) (a b : V) : ℝ :=
  (∑ H ∈ F, internalAcross H A a b) - internalAcross (covered F) A a b

end
end FractionalCuts
