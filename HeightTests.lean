import ClassHeights
import JoinTests

/-!
# The two tour bounds as tests on one filtration at a time

For one chain of families of obstructions, choose a law of even sets.
Pay for the obstructions that survive with bounded monotone heights.
-/

namespace RailBridge.SharedJoins
open Finset Classical
noncomputable section

/-- The graph and the class sizes agree with the parity join test. -/
def ClassHeightTest (d n m : ℕ) : Prop :=
  ∀ (V E K : Type) [Fintype V] [Fintype E] [Fintype K] [DecidableEq K],
    3 ≤ Fintype.card V → Fintype.card K = n →
    ∀ (L : V → K), (∀ i, (univ.filter fun v => L v = i).card = m) →
    ∀ (g : E → V × V),
      Function.Injective (fun e => s((g e).1,(g e).2)) →
      (∃ z : V → Bool, ∀ e, z (g e).1 ≠ z (g e).2) →
      (∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 2*d * ∑ v, q v) →
      (∀ f : V → Bool, PathSubtour.Nonconstant f → 2*d ≤ boundary g f) →
    ∀ Γ, IsChain (· ⊆ ·) Γ → Accounts g L (fun _ => 4/3 * (1/d)) Γ

/-- One even class size suffices for each number of classes. -/
def HeightTest (d : ℕ) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ m, 2 ≤ m ∧ Even m ∧ ClassHeightTest d n m

theorem class_test_iff_heights {d n m : ℕ} : ClassTest d n m ↔ ClassHeightTest d n m := by
  constructor
  · intro h V E K _ _ _ _ hv hk L hL g hi hz hr hc
    apply prices_iff_chains.mp
    intro w hw
    rw [← mul_sum]
    exact h V E K hv hk L hL g hi hz hr hc w hw
  intro h V E K _ _ _ _ hv hk L hL g hi hz hr hc w hw
  rw [mul_sum]
  exact prices_of_chains (h V E K hv hk L hL g hi hz hr hc) w hw

theorem join_test_iff_heights {d : ℕ} : JoinTest d ↔ HeightTest d := by
  simp only [JoinTest,HeightTest,class_test_iff_heights]

end
end RailBridge.SharedJoins

namespace SymmetricLimits
open RailBridge.SharedJoins

theorem half_integral_iff_repair_heights : HalfIntegralBound ↔ HeightTest 2 :=
  half_integral_iff_class_joins.trans join_test_iff_heights

theorem four_thirds_iff_repair_heights (b : ℕ) :
    FourThirdsBound ↔ ∀ d : ℕ, b < d → HeightTest d := by
  simp only [four_thirds_iff_class_joins b,join_test_iff_heights]

#print axioms half_integral_iff_repair_heights
#print axioms four_thirds_iff_repair_heights

end SymmetricLimits
