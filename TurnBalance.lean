import FullTurns

/-!
# Internal mass of pairs

Each ordered pair defines a triple of vertices. The defect of a set
compares the mass of its triples with the mass in a single path.
-/

namespace FractionalCuts
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A full pairing without conditions on cut losses. -/
def Paired (x : V → V → ℝ) (T : V → V → V → ℝ) : Prop :=
  PartialTurns x ∅ T ∧ ∀ v a, used T v a = x v a

/-- Total ordered mass with all three vertices in the set. -/
def tripleMass (T : V → V → V → ℝ) (S : Finset V) : ℝ :=
  ∑ v ∈ S, ∑ a ∈ S, ∑ b ∈ S, T v a b

/-- A path on k vertices has two orders for each of its k minus two turns. -/
def defect (T : V → V → V → ℝ) (S : Finset V) : ℝ :=
  tripleMass T S - 2 * ((S.card : ℝ) - 2)

/-- Proper sets of two or more vertices. -/
def sides (V : Type) [Fintype V] [DecidableEq V] : Finset (Finset V) :=
  univ.filter fun S => 2 ≤ S.card ∧ S ≠ univ

/-- Total ordered mass with only the center in the set. -/
def oneLoss (T : V → V → V → ℝ) (S : Finset V) : ℝ :=
  ∑ v ∈ S, ∑ a ∈ Sᶜ, ∑ b ∈ Sᶜ, T v a b

end
end FractionalCuts
