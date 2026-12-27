import ShoreSums.TenMean
import ShoreSums.Mixture

/-!
# Six-edge cuts under a boundary sum at scale ten

Both laws use the same boundary sum. The uniform law gives a low cost
on large parts. The factors save at the singleton parts.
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
private theorem ten_charge (hg : Quartic g) (hG : Girth g 6) (A : Finset V) (ha : A.Nonempty) :
    (9/40) * ((uniformUnits g 1999 200 A : ℝ) + (outsideSize A : ℝ)) / (4*(1999:ℕ)) +
      (1-9/40) * (2000 * (factorCharge g A : ℝ)/(1999*360) + (2/1999) * outsideSize A) ≤
      (333/4000) * (border g A).card := by
  by_cases h : 4 ≤ A.card
  · simp only [uniformUnits,outsideSize,factorCharge,if_pos h]
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) (border g A).card]
  have hn := card_pos.mpr ha
  have hx : 2 * ((A.card : ℝ) + 1) ≤ (border g A).card := by
    have := paid_counts hg (hG.loopless (by decide)) A
    have := hG A ha (by omega)
    exact_mod_cast (show 2 * (A.card + 1) ≤ (border g A).card by omega)
  interval_cases hA : A.card <;>
    norm_num [hA,uniformUnits,outsideSize,factorCharge,allowance] <;>
    push_cast at hx <;> linarith only [hx]

theorem ShoreSum.ten_price [Nonempty V] [Nonempty (Coloring g)] (hw : ShoreSum g 1999 200)
    (hg : Quartic g) (hG : Girth g 6) (D : Finset E) :
    2*(9/40) * (∑ S, cycleWeight g S * (((clusters g (S ∪ D) univ).parts.card : ℝ) - 1)) +
      (1-9/40) * (∑ k : Coloring g, (Fintype.card (Coloring g) : ℝ)⁻¹ *
        pairExcess g D (firstPair k.val)) ≤ (333/2000) * (univ \ D).card := by
  have h := hw.mixed (D := D) (a := 9/40) (b := 333/4000) (z := 2/1999)
    (Q := fun A => 2000 * (factorCharge g A : ℝ) / (1999*360)) (by decide)
    hg (hG.weaken (by decide)) (by norm_num) (by norm_num) (by norm_num) (ten_charge hg hG)
    (hw.ten_mean hg (hG.loopless (by decide)) hG D)
  exact h.trans_eq (by ring)

open FractionalCuts TSPRealTours
variable [Nontrivial V]

/-- The boundary sum allows disjoint and nested six-edge shores. -/
theorem ten_sum_tours (r : V) (hg : Quartic g) (hc : ∃ k, Proper g k)
    (hG : Girth g 6) (hw : ShoreSum g 1999 200) :
    SubtourFeasible (graphPoint 4 g) ∧
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤
        (1333/1000) * objective c (graphPoint 4 g) := by
  rw [show (1333/1000:ℝ) = 1 + 2 * (333/2000) by norm_num]
  exact coloring_tours (a := 9/40) r hg (hG.loopless (by decide)) hc
    (by norm_num) (by norm_num) (fun [_] => hw.ten_price hg hG)

/-- A bipartition supplies the proper coloring at girth six. -/
theorem bipartite_ten_sum (r : V) (hg : Quartic g) {z : V → Bool}
    (hz : ∀ e, z (g e).1 ≠ z (g e).2) (hG : Girth g 6) (hw : ShoreSum g 1999 200) :
    SubtourFeasible (graphPoint 4 g) ∧
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤
        (1333/1000) * objective c (graphPoint 4 g) := by
  exact ten_sum_tours r hg (OddRing.exists_proper hz hg.degree) hG hw

#print axioms ShoreSum.ten_price
#print axioms ten_sum_tours
#print axioms bipartite_ten_sum

end
end RailBridge.FactorSwap
