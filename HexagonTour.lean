import HexagonConnected
import ParityTour

/-!
# Metric tours from a hexagon walk

The expanded multigraph has even degree at each city and connects all cities.
Thus metric shortcuts give a tour that costs at most the edge sum.
-/

namespace Hexagon

open Finset RailBridge TSPRealTours

theorem Wiring.tour_of_count {V E : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E]
    (w : Wiring V E) (N : Label V E → ℕ)
    (hp : ∀ f : City V → ZMod 2, ∑ a, (N a : ZMod 2) *
      (f (w.link a).1 + f (w.link a).2) = 0)
    (hc : ∀ g : City V → Bool,
      (∀ a, 0 < N a → g (w.link a).1 = g (w.link a).2) → ∀ i j, g i = g j)
    (u : City V) :
    ∃ l, IsTour u l ∧ ∀ c : City V → City V → ℝ, (∀ i j, c i j = c j i) →
      (∀ i, c i i = 0) → (∀ i j k, c i k ≤ c i j + c j k) →
      pathCost c u l u ≤ ∑ a, (N a : ℝ) * c (w.link a).1 (w.link a).2 := by
  classical
  let P := Σ a, Fin (N a)
  have hparity : ∀ f : City V → ZMod 2,
      (∑ p : P, (f (w.link p.1).1 + f (w.link p.1).2)) = 0 := by
    intro f
    rw [Fintype.sum_sigma]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact hp f
  have hconn : ∀ g : City V → Bool,
      (∀ p : P, g (w.link p.1).1 = g (w.link p.1).2) → ∀ i j, g i = g j := by
    intro g hg
    exact hc g fun a hpos => hg ⟨a, ⟨0, hpos⟩⟩
  obtain ⟨l, hl, hcost⟩ := parity_tour u (fun p : P => w.link p.1) hparity hconn
  refine ⟨l, hl, fun c hsym hzero htri => (hcost c hsym hzero htri).trans_eq ?_⟩
  rw [Fintype.sum_sigma]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem Walk.tour {V E : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E]
    {w : Wiring V E} {m : E → ℕ} (hm : Walk w m)
    (q : V → Option Slot) (r : E → Bool) (u : City V) :
    ∃ l, IsTour u l ∧ ∀ c : City V → City V → ℝ, (∀ i j, c i j = c j i) →
      (∀ i, c i i = 0) → (∀ i j k, c i k ≤ c i j + c j k) →
      pathCost c u l u ≤ ∑ a, (w.count m q r a : ℝ) * c (w.link a).1 (w.link a).2 :=
  w.tour_of_count _ (hm.parity q r) (fun _ => hm.constant q r) u

#print axioms Walk.tour

end Hexagon
