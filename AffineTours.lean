import BinaryLength
import RealTourExchange
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Affine maps give lower bounds on tour costs

Each city has an affine map on the same binary vector space.
Its increment changes the input on exit. A zero total increment
makes the input agree at the start and end of a tour.
-/

namespace RailBridge.Transport
open Finset
noncomputable section
local notation "𝔽" => ZMod 2

open TSPRealTours

variable {V I J : Type} {c : V → V → ℝ}
    {X : V → (I → 𝔽) →ᵃ[𝔽] (J → 𝔽)} {L : AddGroupSeminorm (J → 𝔽)}

/-- Each common input gives distances bounded by the cost table. -/
def Short (c : V → V → ℝ) (L : AddGroupSeminorm (J → 𝔽))
    (X : V → (I → 𝔽) →ᵃ[𝔽] (J → 𝔽)) : Prop :=
  ∀ u v a, L (X u a + X v a) ≤ c u v

theorem shift (X : (I → 𝔽) →ᵃ[𝔽] (J → 𝔽)) (a b : I → 𝔽) :
    X (a + b) = X.linear a + X b :=
  X.map_vadd b a

theorem difference (X : (I → 𝔽) →ᵃ[𝔽] (J → 𝔽)) (a b : I → 𝔽) :
    X (a + b) + X b = X.linear a := by
  rw [shift,add_assoc,twice,add_zero]

private theorem path (h : Short c L X) (d : V → I → 𝔽)
    (l : List V) (u r : V) (a : I → 𝔽) :
    L (X u a + X r ((l.map d).sum + a) + (l.map fun v => (X v).linear (d v)).sum)
      ≤ pathCost c u l r := by
  induction l generalizing u a with
  | nil => simpa [pathCost] using h u r a
  | cons v l ih =>
    have ht := le_trans (map_add_le_add L _ _)
      (add_le_add (h u v a) (ih v (d v + a)))
    simp only [List.map_cons,List.sum_cons,pathCost]
    refine le_trans (le_of_eq (congrArg L ?_)) ht
    rw [add_comm (d v) (l.map d).sum,add_assoc (l.map d).sum]
    rw [← difference (X v) (d v) a]
    ac_rfl

/-- The cost of each tour bounds the length of the sum of all linear responses. -/
theorem Short.tour [Fintype V] (h : Short c L X) {d : V → I → 𝔽}
    (hd : ∑ v, d v = 0) {r : V} {l : List V} (hl : IsTour r l) :
    L (∑ v, (X v).linear (d v)) ≤ pathCost c r l r := by
  classical
  have hn : (r :: l).Nodup := List.nodup_cons.mpr ⟨hl.2.1,hl.1⟩
  have hu : (r :: l).toFinset = univ := by
    ext x
    simp [hl.2.2 x]
  rw [← hu,List.sum_toFinset _ hn,List.map_cons,List.sum_cons] at hd ⊢
  have he : (l.map d).sum = d r := add_left_cancel (hd.trans (twice (d r)).symm)
  have hp := path h d l r r 0
  rw [he,add_zero,add_comm (X r 0),← add_zero (d r),difference] at hp
  exact hp

#print axioms Short.tour

end
end RailBridge.Transport
