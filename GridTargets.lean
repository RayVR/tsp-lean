import FourThirds
import BoxCovers

/-!
# The two conjectures and the integer box test

Fix any natural function that tends to infinity.
It can bound the dimension and the number of sites per city.
The covering statement is open in both equivalences.
-/

namespace SymmetricLimits

open FractionalCuts TSPRealTours RailBridge.Layers
noncomputable section


variable {g : ℕ → ℕ}

/-- At denominator two the box cover is equivalent to the half-integral
metric bound, including on graphs that have unit edges. -/
theorem half_integral_iff_box (hg : ∀ t, ∃ n, ∀ m, n ≤ m → t ≤ g m) :
    HalfIntegralBound ↔ BoxCover 2 g :=
  half_integral_iff_paths.trans (paths_iff_box (by decide) hg)

/-- For the general bound the tests can omit any finite initial segment
of the denominators. No restriction on the original metric remains. -/
theorem four_thirds_iff_box (b : ℕ) (hg : ∀ t, ∃ n, ∀ m, n ≤ m → t ≤ g m) :
    FourThirdsBound ↔ ∀ d : ℕ, b < d → BoxCover d g := by
  rw [four_thirds_iff_paths b]
  exact forall_congr' fun d => forall_congr' fun h => paths_iff_box (by omega) hg

#print axioms four_thirds_iff_box
#print axioms half_integral_iff_box

end
end SymmetricLimits
