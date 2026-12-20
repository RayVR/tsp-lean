import ColorTour
import InflatedPrice
import TriangleColorPrice
import RationalSplitCover

/-!
# Complementary colors on cubic graphs with triangles and doubled paths

Replace each cubic vertex with a triangle. Replace each edge with a path.
Each segment has two copies. The path lengths can differ.
-/

namespace CutParityLaw.Triangles

open Finset RailBridge RailBridge.Subdivision RailMixture FractionalCuts TSPRealTours

variable {I V : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {R : Equiv.Perm (I × Bool)} {L : I → List V}
    (r : V) (hR : ∀ p, p.1 ≠ (R p).1) (htri : ∀ p, R (R (R p)) = p)
    (h3 : ∀ f : I × Bool → Bool, (∀ p, f (R p) = f p) →
      PathSubtour.Nonconstant f →
      3 ≤ (univ.filter fun i => f (i,false) ≠ f (i,true)).card)
    (hL : ∀ i, 2 ≤ (L i).length) (hc : ∀ v, ∃ i, v ∈ L i)

include hR htri h3 hL hc

/-- A single set of repairs connects the two colors for one sixth of the total price or less. -/
theorem cubic_inflation_price
    (w : (I × Bool) ⊕ (RailEdge L × Bool) → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ s h, EvenState (inflated r L R) s ∧ Connected (inflated r L R) (s ∪ h) ∧
      Connected (inflated r L R) (sᶜ ∪ h) ∧
      (∑ e ∈ h, w e) ≤ ∑ e, (1 : ℝ) / 6 * w e := by
  obtain ⟨k, hk, D, hd, hfreq⟩ := exists_matching_cover R hR (four_of_three htri h3) htri
  exact inflated_price r hL hc
    (fun a ha u _ => triangle_color_price htri h3 hk hd hfreq a ha u) w hw

variable [Fintype V] [DecidableEq V] [Nontrivial V]

/-- One distribution of tours meets the bound for all symmetric metrics. -/
theorem cubic_inflation_tours :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ a, 0 ≤ q a) ∧ (∑ a, q a = 1) ∧ (∀ a, IsTour r (l a)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ a, q a * pathCost c r (l a) r) ≤
        4 / 3 * objective c (graphPoint 4 (inflated r L R)) := by
  have hp := cubic_inflation_price r hR htri h3 hL hc
  obtain ⟨_, _, _, ha, _, _⟩ := hp (fun _ => 0) (fun _ => le_rfl)
  exact complementary_tours r (connected_mono ha (subset_univ _)) (inflated_even_all r L R) hp

#print axioms cubic_inflation_price
#print axioms cubic_inflation_tours

end CutParityLaw.Triangles
