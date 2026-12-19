import ChainCycleCuts
import ChainExtreme
import RotationCuts
import SquarePacking
import SquareChainCut
import SquareChainMixture

/-!
# Equal tour weights for chains of squares

One matching cover suffices for all chain lengths, all twists and all unit paths.
The quotient also gives a sufficient condition to exclude the cycle-cut class.
-/

namespace RailBridge.Subdivision

open Finset RailMixture FractionalCuts

/-- The number of tours depends only on the base rotation.
Each edge has three or more squares. The unit paths can have different lengths. -/
theorem square_chains {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (R : Equiv.Perm (B × Bool)) (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ g : B → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : B × Bool => g p.1 ≠ g (R p).1).card) :
    ∃ k, 0 < k ∧ Cover (cubicRotation R) k ∧
      ∀ (n : ℕ) (hn : 3 ≤ n) (t : (B × Fin n) × Bool → Bool)
        (X : Type) [Fintype X] [DecidableEq X] (r : X)
        (L : (B × Fin n) × Bool → List X),
        (∀ i, (L i).Nodup) → (∀ i j, i ≠ j → (L i).Disjoint (L j)) →
        (∀ x, ∃ i, x ∈ L i) → (∀ i, 2 ≤ (L i).length) → 3 ≤ Fintype.card X →
        ∃ x : X → X → ℝ,
          (∀ c : X → X → ℝ, (∀ u v, c u v = c v u) →
            objective c x = (∑ i, line c (L i)) +
              portSum r L (squareCaps (chainPerm (Nat.le_of_succ_le hn) R) t) c / 2) ∧
          x ∈ Set.extremePoints ℝ {y | SubtourFeasible y} ∧
          (∀ u v, x u v = 0 ∨ x u v = 1 / 2 ∨ x u v = 1) ∧
          ((∀ p, R (R p) ≠ p) → ¬ HasStrictCycleCuts x) ∧
          EqualTours r x (2 * k) := by
  obtain ⟨k,hk,hD⟩ := cubicRotation_cover R hR h4
  refine ⟨k,hk,hD,?_⟩
  intro n hn t X _ _ r L hall hd hcover hL hcard
  letI : Nonempty ((B × Fin n) × Bool) := ⟨(hcover r).choose⟩
  have hn' : 2 ≤ n := Nat.le_of_succ_le hn
  let a := chainPerm hn' R
  obtain ⟨hne,hsep⟩ := chainPerm_separated hn' R hR
  have h4a := square_chain_cut n hn' R hR h4 (chainEnd hn') (fun _ => rfl) a
    (chainPerm_end hn' R) (chainPerm_step hn' R)
  have hcap := squareCaps_four_separated a hne h4a hsep t
  obtain ⟨x,hx,he⟩ := exists_factor_point r L hall hd hcover hL _
    (squareCaps_ne a t hne) hcap
  obtain ⟨hext,hhalf⟩ := square_chain_extreme hn R t r L hd hcover hL hcard hall hx he
  refine ⟨x,he,hext,hhalf,not_cycleCuts_square_chain hn' hx hd hL he hR,
    square_chain_mixture hn R hk hD t r L hcover hL hcard he ?_⟩
  exact connected_of_three_cut _ (fun g hg => le_trans (by decide : 3 ≤ 4) (hcap g hg))

#print axioms square_chains

end RailBridge.Subdivision
