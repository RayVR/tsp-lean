import OrientedCuts
import CliqueTrees

/-!
# Two levels of disjoint sets

Each family B has disjoint pieces. Its union is a block.
The orientations put the positive side of a block on its interior
and the positive side of each piece on its complement.
-/

namespace FractionalCuts
open Finset CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Disjoint pieces. -/
def Separated (B : Finset (Finset V)) : Prop :=
  ∀ A ∈ B, ∀ D ∈ B, A ≠ D → Disjoint A D

/-- Two vertices in different pieces of the same block. -/
def apart (B : Finset (Finset V)) (a b : V) : Prop :=
  a ∈ covered B ∧ b ∈ covered B ∧ ¬ ∃ A ∈ B, a ∈ A ∧ b ∈ A

/-- The cut cost of a block with outer weight g and piece weight w. -/
def blockPrice (B : Finset (Finset V)) (g w : ℝ) (a b : V) : ℝ :=
  g * delta (covered B) a b + ∑ A ∈ B, w * delta Aᶜ a b

/-- The signed turn cost of a block with outer weight g and piece weight w. -/
def blockTurn (B : Finset (Finset V)) (g w : ℝ) (v a b : V) : ℝ :=
  g * signTurn (covered B) v a b + ∑ A ∈ B, w * signTurn Aᶜ v a b

/-- A block has its own side of each of the three pairs in the triple. -/
def majority (B : Finset (Finset V)) (v a b : V) : Prop :=
  (v ∈ covered B ∧ a ∈ covered B) ∨ (v ∈ covered B ∧ b ∈ covered B) ∨
    (a ∈ covered B ∧ b ∈ covered B)

/-- Some piece contains a pair. -/
def repeatsPiece (B : Finset (Finset V)) (v a b : V) : Prop :=
  ∃ A ∈ B, (v ∈ A ∧ a ∈ A) ∨ (v ∈ A ∧ b ∈ A) ∨ (a ∈ A ∧ b ∈ A)

end
end FractionalCuts
