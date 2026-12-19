import TriangleSpacing
import CubicDarts

/-!
# Spacing in a cubic graph

The local condition restricts short cycles near the root edge.
-/

namespace CutParityLaw.Triangles

open SimpleGraph RailBridge.Subdivision

noncomputable section

variable {V : Type} {G : SimpleGraph V}

/-- Each nonroot edge has an endpoint with no third edge to a root endpoint. -/
def RootShortFree
    (d : (↥G.edgeSet × Bool) ≃ G.Dart)
    (r : ↥G.edgeSet) : Prop :=
  ∀ i, i ≠ r → ∃ b : Bool, ∀ (c : Bool) (p : ↥G.edgeSet × Bool),
    (d p).fst = (d (i,b)).fst → p.1 ≠ i → p.1 ≠ r →
      (d p).fst ≠ (d (r,c)).fst ∧ (d p).snd ≠ (d (r,c)).fst

/-- The condition at the ends gives the required separation. -/
theorem spaced_of_root_short_free
    (d : (↥G.edgeSet × Bool) ≃ G.Dart)
    (R : Equiv.Perm (↥G.edgeSet × Bool))
    (he : ∀ p, (d p).edge = p.1.val)
    (hsame : ∀ p q, Same R p q ↔ (d p).fst = (d q).fst)
    (r : ↥G.edgeSet) (hshort : RootShortFree d r) :
    Spaced R r := by
  intro i hir
  obtain ⟨b,hb⟩ := hshort i hir
  refine ⟨b,fun c p q hip hrq hpi hpr => ?_⟩
  have hp : (d p).fst = (d (i,b)).fst := (hsame _ _).mp hip |>.symm
  have hq : (d q).fst = (d (r,c)).fst := (hsame _ _).mp hrq |>.symm
  obtain ⟨hfst,hsnd⟩ := hb c p hp hpi hpr
  intro hpq
  have hedge : (d p).edge = (d q).edge := by
    rw [he, he, hpq]
  rcases (G.dart_edge_eq_iff (d p) (d q)).mp hedge with hd | hd
  · exact hfst (by rw [hd, hq])
  · exact hsnd (by simpa [hd] using hq)

#print axioms spaced_of_root_short_free

end

end CutParityLaw.Triangles
