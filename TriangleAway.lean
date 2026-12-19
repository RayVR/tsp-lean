import TriangleEightCut

/-!
# Triangles disjoint from the root label
-/
namespace CutParityLaw.Triangles

open Finset RailBridge RailBridge.Subdivision

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

def remote (R : Equiv.Perm (I × Bool)) (r : I) (p : I × Bool) : Bool :=
  decide (p.1 ≠ r ∧ (R p).1 ≠ r ∧ (R (R p)).1 ≠ r)

def away (R : Equiv.Perm (I × Bool)) (r : I) (z : I → Bool) (p : I × Bool) : Bool :=
  remote R r p && majority R z p

variable {R : Equiv.Perm (I × Bool)}

omit [Fintype I] in
theorem remote_eq (htri : ∀ p, R (R (R p)) = p) (r : I) (p : I × Bool) :
    remote R r (R p) = remote R r p := by
  simp only [remote,decide_eq_decide]
  rw [htri]
  tauto

omit [Fintype I] in
theorem away_eq (htri : ∀ p, R (R (R p)) = p) (r : I) (z : I → Bool) (p : I × Bool) :
    away R r z (R p) = away R r z p := by
  rw [away,away,remote_eq htri,← majority_rotate R z htri p]

end
end CutParityLaw.Triangles
