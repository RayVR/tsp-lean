import FactorContacts.EightPrice

/-!
# Quartic graphs of girth eight with arbitrary cuts of size eight

The smallest two-color cycles can now have eight edges.
Average all proper colorings before the choice of repairs.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {L A : Finset V} {u v : V}
    {k : E → Fin 4} {t : ℕ}

open CycleMixture FractionalCuts TSPRealTours
variable [Nontrivial V]

/-- The number of disjoint shores with eight exits has no limit. -/
theorem girth_eight_tours (r : V) (hg : Quartic g) (hc : ∃ k, Proper g k) (hG : Girth g 8)
    (h8 : ∀ A : Finset V, 4 ≤ A.card → 4 ≤ Aᶜ.card → 8 ≤ (border g A).card) :
    SubtourFeasible (graphPoint 4 g) ∧
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤
        (5429/4072 - 1357/(4072 * Fintype.card V)) * objective c (graphPoint 4 g) := by
  have ratio : (5429/4072 - 1357/(4072 * Fintype.card V) : ℝ) =
      1 + 2*(1357/8144 - 1357/(8144 * Fintype.card V)) := by ring
  rw [ratio]
  exact coloring_tours (a := 194/509) r hg (hG.loopless (by decide)) hc
    (by norm_num) (by norm_num) (fun [_] => girth_eight_price hg hG h8)

/-- A bipartition supplies the proper coloring. -/
theorem bipartite_girth_eight (r : V) (hg : Quartic g) {z : V → Bool}
    (hz : ∀ e, z (g e).1 ≠ z (g e).2) (hG : Girth g 8)
    (h8 : ∀ A : Finset V, 4 ≤ A.card → 4 ≤ Aᶜ.card → 8 ≤ (border g A).card) :
    SubtourFeasible (graphPoint 4 g) ∧
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤
        (5429/4072 - 1357/(4072 * Fintype.card V)) * objective c (graphPoint 4 g) := by
  exact girth_eight_tours r hg (OddRing.exists_proper hz hg.degree) hG h8

#print axioms girth_eight_tours
#print axioms bipartite_girth_eight

end
end RailBridge.FactorSwap
