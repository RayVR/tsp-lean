import ShoreSums.NineMean
import ShoreSums.Mixture

/-!
# A nine-exit average at girth eight

The boundary sum now includes three parts of the graph with
six exits each. Each vertex in the complement of a disjoint family
also covers one twelfth of an exit.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {L A : Finset V} {u v : V}
    {k : E → Fin 4} {t : ℕ}
    {f : V → Finset V} {R : Finset V} {w r : ℕ}

omit [Fintype V] in
private theorem nine_charge (hg : Quartic g) (hG : Girth g 8) (A : Finset V) (ha : A.Nonempty) :
    (85/254) * ((uniformUnits g 108 12 A : ℝ) + (outsideSize A : ℝ)) / (4*(108:ℕ)) +
      (1-85/254) * ((if 4 ≤ A.card then ((border g A).card : ℝ) / 9 else 0) +
        (107/432) * outsideSize A) ≤ (761/9144) * (border g A).card := by
  by_cases h : 4 ≤ A.card
  · simp only [uniformUnits,outsideSize,if_pos h]
    push_cast
    linarith only
  have hn := card_pos.mpr ha
  have hx : 2 * ((A.card : ℝ) + 1) ≤ (border g A).card := by
    have := paid_counts hg (hG.loopless (by decide)) A
    have := hG A ha (by omega)
    exact_mod_cast (show 2 * (A.card + 1) ≤ (border g A).card by omega)
  interval_cases hA : A.card <;>
    norm_num [hA,uniformUnits,outsideSize] <;> push_cast at hx <;> linarith only [hx]

theorem ShoreSum.nine_price [Nonempty V] [Nonempty (Coloring g)] (hw : ShoreSum g 108 12)
    (hg : Quartic g) (hG : Girth g 8) (D : Finset E) :
    2*(85/254) * (∑ S, cycleWeight g S * (((clusters g (S ∪ D) univ).parts.card : ℝ) - 1)) +
      (1-85/254) * (∑ k : Coloring g, (Fintype.card (Coloring g) : ℝ)⁻¹ *
        pairExcess g D (firstPair k.val)) ≤ (761/4572) * (univ \ D).card := by
  have h := hw.mixed (D := D) (a := 85/254) (b := 761/9144) (z := 107/432)
    (Q := fun A => if 4 ≤ A.card then ((border g A).card : ℝ) / 9 else 0) (by decide)
    hg (hG.weaken (by decide)) (by norm_num) (by norm_num) (by norm_num) (nine_charge hg hG)
    (hw.nine_mean hg (hG.loopless (by decide)) hG D)
  exact h.trans_eq (by ring)

open FractionalCuts TSPRealTours
variable [Nontrivial V]

/-- A boundary sum of nine exits after the first large set suffices at girth eight. -/
theorem nine_sum_tours (r : V) (hg : Quartic g) (hc : ∃ k, Proper g k)
    (hG : Girth g 8) (hw : ShoreSum g 108 12) :
    SubtourFeasible (graphPoint 4 g) ∧
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤
        (3047/2286) * objective c (graphPoint 4 g) := by
  rw [show (3047/2286:ℝ) = 1 + 2 * (761/4572) by norm_num]
  exact coloring_tours (a := 85/254) r hg (hG.loopless (by decide)) hc
    (by norm_num) (by norm_num) (fun [_] => hw.nine_price hg hG)

/-- A bipartition supplies the proper coloring. -/
theorem bipartite_nine_sum (r : V) (hg : Quartic g) {z : V → Bool}
    (hz : ∀ e, z (g e).1 ≠ z (g e).2) (hG : Girth g 8) (hw : ShoreSum g 108 12) :
    SubtourFeasible (graphPoint 4 g) ∧
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤
        (3047/2286) * objective c (graphPoint 4 g) := by
  exact nine_sum_tours r hg (OddRing.exists_proper hz hg.degree) hG hw

#print axioms ShoreSum.nine_price
#print axioms nine_sum_tours
#print axioms bipartite_nine_sum

end
end RailBridge.FactorSwap
