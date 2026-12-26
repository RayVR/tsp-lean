import CyclicTargets
import LabelDistances

/-!
# The two four-thirds statements as unit distance inequalities

Select one cyclic label at each city. Test the sum of the drops
in integer height from each city's layer to the next. The only
smoothness condition concerns pairs at unit distance.
-/

namespace RailBridge.Layers
open Finset FractionalCuts TSPRealTours PathMinimum

/-- The labels must work for all height functions at once. -/
def LabelTest (d : ℕ) (g : ℕ → ℕ) : Prop :=
  ∀ t : ℕ, 3 ≤ t → ∃ r s n : ℕ, t ≤ r ∧ t ≤ s ∧
  ∀ (W A : Type) [Fintype W] [DecidableEq W] [Fintype A]
    (u : W → A → ℕ) (y : W → W → ℝ), NetBox d g r s n u y →
    ∃ h : W → ZMod s, ∀ F, UnitHeights u h (r*s) F →
      (heightDrop u h F : ℝ) ≤
        4/3 * objective (fun i j => (boxDist u i j : ℝ)) y + Fintype.card W * (r : ℝ)

variable {d : ℕ} {g : ℕ → ℕ}

theorem cyclic_iff_labels : CyclicTest d g ↔ LabelTest d g := by
  unfold CyclicTest LabelTest
  refine forall_congr' fun t => forall_congr' fun _ => exists_congr fun r =>
    exists_congr fun s => exists_congr fun n => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  refine forall_congr' fun W => forall_congr' fun A => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun u =>
    forall_congr' fun y => forall_congr' fun h => ?_
  haveI : Nonempty W := Fintype.card_pos_iff.mp (by have := h.size; omega)
  rw [← Nat.cast_mul,cyclic_iff_heights]

#print axioms cyclic_iff_labels

end RailBridge.Layers

namespace SymmetricLimits
open RailBridge.Layers

variable {g : ℕ → ℕ}

/-- At denominator two the unit distance test includes all half-integral inputs. -/
theorem half_integral_iff_labels (hg : ∀ t, ∃ n, ∀ m, n ≤ m → t ≤ g m) :
    HalfIntegralBound ↔ LabelTest 2 g :=
  (half_integral_iff_cyclic hg).trans cyclic_iff_labels

/-- A bound on integer heights suffices for the general conjecture. -/
theorem four_thirds_iff_labels (b : ℕ) (hg : ∀ t, ∃ n, ∀ m, n ≤ m → t ≤ g m) :
    FourThirdsBound ↔ ∀ d : ℕ, b < d → LabelTest d g := by
  rw [four_thirds_iff_cyclic b hg]
  exact forall_congr' fun _ => forall_congr' fun _ => cyclic_iff_labels

#print axioms four_thirds_iff_labels
#print axioms half_integral_iff_labels

end SymmetricLimits
