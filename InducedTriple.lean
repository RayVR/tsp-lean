import InducedPrice
import TripleStrength

/-!
# Induced matching prices for triple projections

The minimum weight bound for a large cut of a triple projection is `8/3`. The generic
induced matching price then charges `10/3` for each separated pair.
-/

namespace FractionalCuts

open Finset CutObjectives HalfCuts

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Separated endpoint pairs charge `10/3` on a symmetric triple projection. -/
theorem TripleWeights.induced_price
    {J : Type} [Fintype J] [DecidableEq J]
    {U : V → V → V → ℝ} (hu : TripleWeights U)
    (d : V → V → ℕ)
    (hs : ∀ a b, d a b = d b a) (hd : ∀ a, d a a = 0)
    (ht : ∀ a b c, d a c ≤ d a b + d b c)
    (A B : J → V) (hcard : 2 ≤ Fintype.card J)
    (hpairs : ∀ i, 1 ≤ d (A i) (B i))
    (hAA : ∀ i j, i ≠ j → 2 ≤ d (A i) (A j))
    (hAB : ∀ i j, i ≠ j → 2 ≤ d (A i) (B j))
    (hBA : ∀ i j, i ≠ j → 2 ≤ d (B i) (A j))
    (hBB : ∀ i j, i ≠ j → 2 ≤ d (B i) (B j)) :
    (10 / 3 : ℝ) * (Fintype.card J : ℝ) ≤
      objective (fun u v ↦ (d u v : ℝ)) (used U) := by
  have hlarge (S : Finset V) (hS : 2 ≤ S.card) (hSc : 2 ≤ Sᶜ.card) :
      (8 / 3 : ℝ) ≤ cutWeight (used U) S := by
    have hslack := FractionalCuts.TripleWeights.cut_slack hu S ⟨hS, hSc⟩
    unfold slack at hslack
    linarith
  convert (FractionalCuts.TripleWeights.feasible hu).induced_price_of_large_cut
    d hs hd ht A B hcard (8 / 3) hlarge hpairs hAA hAB hBA hBB using 1
  ring

#print axioms TripleWeights.induced_price

end
end FractionalCuts
