import OddRings.Frame

/-!
# Internal and full cuts of one odd block

The internal boundary has size three or more on a split block.
With constant exterior bits, any set of two or more cities has six exits.
-/

namespace RailBridge.OddRing
open Finset Uniform
noncomputable section

open Paired PairRank

def rim (y : Site → Bool) (b : Bool) :=
  minority (y ∘ front) b + minority (y ∘ back) b

private def bits (a b c d e f h i j : Bool) : Site → Bool := ![a,b,c,d,e,f,h,i,j]

private theorem values (a b c d e f h i j : Bool) :
    let y := bits a b c d e f h i j
    (PathSubtour.Nonconstant y → 3 ≤ boundary pole y) ∧
    ∀ z : Bool, (1 ≤ minority y z → 4 ≤ boundary pole y + rim y z) ∧
      (2 ≤ minority y z → 6 ≤ boundary pole y + rim y z) := by
  revert a b c d e f h i j
  unfold PathSubtour.Nonconstant
  decide +kernel

theorem pole_bounds (y : Site → Bool) :
    (PathSubtour.Nonconstant y → 3 ≤ boundary pole y) ∧
    ∀ z : Bool, (1 ≤ minority y z → 4 ≤ boundary pole y + rim y z) ∧
      (2 ≤ minority y z → 6 ≤ boundary pole y + rim y z) := by
  have h : y = bits (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) (y 6) (y 7) (y 8) := by
    funext i
    fin_cases i <;> rfl
  rw [h]
  exact values _ _ _ _ _ _ _ _ _

#print axioms pole_bounds

end
end RailBridge.OddRing
