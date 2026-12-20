import MarkedColor
import TracePrice
import JunctionTour

/-!
# The exact reserve of a cut with four edges

The probability of a cut of one color fixes the total repair use on the cut.
The four allowances can have arbitrary proportions.
-/

namespace RailBridge.TwoPort
open Finset

variable {V W E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    {g : E → V × V} {a : Port → V} {h : F → W × W} {b : Port → W}
    {B : Finset E} {C : Finset F} {x : Fin 3 → ℝ} {t : ℝ} {p q : Split → ℝ}

theorem trace_distribution (hl : TracePrices g a B x t p) (hr : TracePrices h b C x t q)
    (hx : ∀ i, 0 ≤ x i) (ht : 0 ≤ t) (hu : (∑ i, x i) + t = 1)
    (hcompat : ∀ k, p (some k) + q (some k) ≤ 1)
    {κ : Port → ℝ} (hk : ∀ j, 0 ≤ κ j) (hs : ∑ j, κ j = t) :
    ∃ (I : Type) (_ : Fintype I) (z : I → ℝ) (T H : I → Finset (E ⊕ F ⊕ Port)),
      (∀ j, 0 ≤ z j) ∧ (∑ j, z j = 1) ∧
      (∀ j, EvenState (junction g a h b) (T j)) ∧
      (∀ j, Connected (junction g a h b) (T j ∪ H j)) ∧
      (∀ j, Connected (junction g a h b) ((T j)ᶜ ∪ H j)) ∧
      (∀ e, Use z H e ≤ budget B C κ e) ∧
      (∑ j, z j * singleColor (T j)) = t := by
  apply marked_colors singleColor
  intro w hw u
  rw [budget_sum]
  exact trace_price hl hr hx ht hu hcompat hk hs w hw u

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
open TSPRealTours FractionalCuts

/-- The charge for a cut edge is its allowance times its metric cost. -/
theorem trace_tours (hl : TracePrices g a B x t p) (hr : TracePrices h b C x t q)
    (hx : ∀ i, 0 ≤ x i) (ht : 0 ≤ t) (hu : (∑ i, x i) + t = 1)
    (hcompat : ∀ k, p (some k) + q (some k) ≤ 1)
    {κ : Port → ℝ} (hk : ∀ j, 0 ≤ κ j) (hs : ∑ j, κ j = t) (r : V ⊕ W) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List (V ⊕ W)),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V ⊕ W → V ⊕ W → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) +
        ((∑ e ∈ Bᶜ, c (.inl (g e).1) (.inl (g e).2)) +
         (∑ e ∈ Cᶜ, c (.inr (h e).1) (.inr (h e).2)) +
         (∑ j, c (.inl (a j)) (.inr (b j)))) / 6 ≤
          4 / 3 * objective c (graphPoint 4 (junction g a h b)) +
            ∑ j, κ j * c (.inl (a j)) (.inr (b j)) := by
  apply junction_tours_of_price (junction_even hl.total hr.total)
  intro w hw
  simpa only [mul_zero, add_zero] using trace_price hl hr hx ht hu hcompat hk hs w hw 0

#print axioms trace_distribution
#print axioms trace_tours

end RailBridge.TwoPort
