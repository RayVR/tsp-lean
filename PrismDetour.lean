import CombGap
import OddConditioning
import TourPermutation
import LiftedSubtour

/-!
For a pair of matched indices, the first segment includes two more columns.
The second segment follows the direct path. Each segment goes from one anchor to the next.
-/

namespace PrismDetour
open Finset SelectedCutTours

abbrev Col (I : Type) := I × Fin 3
abbrev City (I : Type) := Col I × Bool

variable {I : Type} [LinearOrder I] [Fintype I]

def anchor (i : I) : City I := ((i,0),false)

/-- Each segment has two base columns. Only the smaller index takes the detour. -/
def interior (i j : I) : List (City I) :=
  [((i,0),true)] ++
    (if i < j then [((i,2),true), ((i,2),false), ((j,2),false), ((j,2),true)] else []) ++
    [((i,1),true), ((i,1),false)]

def segment (σ : Equiv.Perm I) (i j : I) : List (City I × City I) :=
  arcs (anchor i) (interior i j) (anchor (σ i))

/-- A matching edge controls two segments of the path. -/
def block (σ : Equiv.Perm I) (i j : I) :=
  segment σ i j ++ segment σ j i

def uses (σ : Equiv.Perm I) (i j : I) (u v : City I) : Prop :=
  (u,v) ∈ block σ i j ∨ (v,u) ∈ block σ i j

instance usesDecidable (σ : Equiv.Perm I) (i j : I) (u v : City I) :
    Decidable (uses σ i j u v) := by unfold uses; infer_instance

/-- Each edge event lists the matching variables that select the edge. -/
def event (σ : Equiv.Perm I) (e : City I × City I) : Finset (I × I) :=
  univ.filter fun a => a.1 < a.2 ∧ uses σ a.1 a.2 e.1 e.2

noncomputable def liftEdges (σ : Equiv.Perm I) (w : I → I → ℝ) (u v : City I) : ℝ :=
  ∑ e ∈ event σ (u,v), w e.1 e.2

def Connected (σ : Equiv.Perm I) : Prop :=
  ∀ s : I → Bool, (∀ i, s (σ i) = s i) → ∀ i j, s i = s j

end PrismDetour
