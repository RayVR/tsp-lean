import RailPairTours
import RailSquarePoint

/-!
# Four paths with a specified contact law

The test applies before the shortcuts. Each tour then has a cost bound
for all symmetric metrics.
-/

namespace RailBridge.Join.TwoRails

open Finset

noncomputable section

open TSPRealTours FractionalCuts

theorem square_tours (L M : Bool → ℕ) {q : Fin 7 → ℝ}
    (hn : ∀ j, 0 ≤ q j) (hs : ∑ j, q j = 1)
    (h₀ : q 0 = q 1) (h₂ : q 2 = q 3) (h₄ : q 4 = q 5) (h₆ : q 6 = 1/3)
    (hq : q 0 ≤ 1/6) (v : SquareCities L M) :
    SubtourFeasible (squarePoint L M) ∧
    ∃ (I : Type) (_ : Fintype I) (t : I → Fin 7) (p : I → ℝ)
        (l : I → List (SquareCities L M)),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      (∀ j, (∑ i, if t i = j then p i else 0) = q j) ∧
      (∀ i, 0 < p i → IsTour v (l i)) ∧
      ∀ c : SquareCities L M → SquareCities L M → ℝ,
        (∀ x y, c x y = c y x) → (∀ x, c x x = 0) → (∀ x y, 0 ≤ c x y) →
        (∀ x y z, c x z ≤ c x y + c y z) →
      (∑ i, p i * pathCost c v (l i) v) ≤ 4/3 * objective c (squarePoint L M) := by
  obtain ⟨hfeas,hval⟩ := rail_square_point L M
  obtain ⟨I,hI,t,p,l,hw,ht,hp,hl,hcost⟩ := joint_pattern_tours
    (W := fun r => Fin (L r + 1)) (D := fun r => Fin (L r))
    (X := fun r => Fin (M r + 1)) (A := fun r => Fin (M r))
    (fun r => pathStep (L r)) (fun r => pathTip (L r))
    (fun r => pathStep (M r)) (fun r => pathTip (M r))
    (fun r => path_connected (L r)) (fun r => path_parity (L r))
    (fun r => path_connected (M r)) (fun r => path_parity (M r))
    hn hs h₀ h₂ h₄ h₆ (β := 2/3) (γ := 2/3) (common_budget.mpr (by linarith only [hq])) v
  refine ⟨hfeas,I,hI,t,p,l,hw,ht,hp,hl,fun c hc hz hn htri => ?_⟩
  rw [hval c hc]
  refine (hcost c hc hz hn htri).trans_eq ?_
  simp only [tip, pathStep]
  ring

#print axioms square_tours


end
end RailBridge.Join.TwoRails
