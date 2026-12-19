import TriangleOutside
import TriangleDistinct

/-!
# Spacing around a root label

One end of each other label has no second link to a root triangle.
-/

namespace CutParityLaw.Triangles

open Finset RailBridge.Subdivision

noncomputable section

variable {I : Type} [DecidableEq I]

/-- One side of each nonroot label has no second link to the root triangles. -/
def Spaced (R : Equiv.Perm (I × Bool)) (r : I) : Prop :=
  ∀ i, i ≠ r → ∃ b : Bool, ∀ (c : Bool) (p q : I × Bool),
    Same R (i,b) p → Same R (r,c) q → p.1 ≠ i → p.1 ≠ r → p.1 ≠ q.1

/-- The mark on the selected side differs from each root mark. -/
theorem Spaced.sep {R : Equiv.Perm (I × Bool)} {r : I}
    (h : Spaced R r) {D : Finset I} (hd : Matching R D)
    {i : I} (hi : i ≠ r) (hr : r ∉ D) (hiD : i ∉ D) :
    separate R D r i := by
  obtain ⟨b,hb⟩ := h i hi
  refine ⟨b,fun c => ?_⟩
  apply hb c (mark R D (i,b)) (mark R D (r,c))
  · exact same_mark R D (i,b)
  · exact same_mark R D (r,c)
  · intro he
    exact hiD (he.symm ▸ mark_mem hd (i,b))
  · intro he
    exact hr (he.symm ▸ mark_mem hd (i,b))

#print axioms Spaced.sep

end
end CutParityLaw.Triangles
