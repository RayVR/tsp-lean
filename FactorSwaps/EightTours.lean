import FactorSwaps.SixTours

/-!
# Five disjoint shores with eight exits

A total deficit of ten in each layer permits cuts of size eight.
The uniform law now uses four levels and has mass 26/131.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B : Finset V} {u v : V}
    {k : E → Fin 4}


open CycleMixture FractionalCuts TSPRealTours
open scoped Classical

omit [Fintype V] [DecidableEq E] in
theorem Girth.weaken {m n : ℕ} (hG : Girth g n) (h : m ≤ n) : Girth g m :=
  fun S hs ht => hG S hs (ht.trans_le h)

theorem eight_levels (hg : Quartic g) (hG : Girth g 4)
    (h8 : ∀ A : Finset V, 4 ≤ A.card → 4 ≤ Aᶜ.card → 8 ≤ (border g A).card)
    {s : ℕ} (hs : 1 ≤ s) (ha : s ≤ A.card) (hb : s ≤ (univ \ A).card) :
    2 * (min s 3 + 1) ≤ (border g A).card := by
  have hl := hG.loopless (by decide)
  by_cases h : A.card < 4
  · have := paid_counts hg hl A
    have := hG A (card_pos.mp (by omega)) (by omega)
    omega
  rw [← Finset.compl_eq_univ_sdiff] at hb
  by_cases h' : Aᶜ.card < 4
  · have := paid_counts hg hl Aᶜ
    have := hG Aᶜ (card_pos.mp (by omega)) (by omega)
    rw [← border_compl]
    omega
  have := h8 A (by omega) (by omega)
  omega

private theorem eight_charge (hg : Quartic g) (hG : Girth g 6)
    (h8 : ∀ A : Finset V, 4 ≤ A.card → 4 ≤ Aᶜ.card → 8 ≤ (border g A).card)
    (ha : A.Nonempty) (hs : A.card ≤ (univ \ A).card) :
    2*(26/131)*levelFee 3 A + (1-26/131)*(factorCharge g A / (360:ℝ)) ≤
      349/4192 * (border g A).card := by
  have hn := card_pos.mpr ha
  have hc := eight_levels hg (hG.weaken (by decide)) h8 hn le_rfl hs
  by_cases h4 : 4 ≤ A.card
  · have h : (8:ℝ) ≤ (border g A).card := by
      exact_mod_cast (show 8 ≤ (border g A).card by omega)
    rw [factorCharge,if_pos h4,levelFee,min_eq_right (by omega)]
    push_cast
    linarith
  have h : 2 * ((A.card : ℝ) + 1) ≤ (border g A).card := by
    rw [min_eq_left (by omega)] at hc
    exact_mod_cast hc
  rw [factorCharge,if_neg h4]
  unfold levelFee allowance
  interval_cases hA : A.card <;> norm_num [hA] <;> push_cast at h <;> linarith only [h]

theorem eight_price [Nonempty V] [Nonempty (Coloring g)] (hg : Quartic g) (hG : Girth g 6)
    (h8 : ∀ A : Finset V, 4 ≤ A.card → 4 ≤ Aᶜ.card → 8 ≤ (border g A).card)
    (h5 : ∀ F : Finset (Finset V), (F : Set (Finset V)).PairwiseDisjoint id →
      (∀ A ∈ F, 4 ≤ A.card ∧ 4 ≤ Aᶜ.card ∧ (border g A).card = 8) → F.card ≤ 5) (D : Finset E) :
    2*(26/131) * (∑ S, cycleWeight g S * (((clusters g (S ∪ D) univ).parts.card : ℝ) - 1)) +
      (1-26/131) * (∑ k : Coloring g, (Fintype.card (Coloring g) : ℝ)⁻¹ *
        pairExcess g D (firstPair k.val)) ≤
      (349/2096 - 13/(2096 * Fintype.card V)) * (univ \ D).card := by
  have h := packed_price (a := 26/131) (b := 349/4192) (c := 13/4192) (m := 3)
    hg hG (eight_packed hg (hG.loopless (by decide)) h8 h5) (fun {_ _} => eight_levels hg (hG.weaken (by decide)) h8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ => eight_charge hg hG h8) D
  refine h.trans_eq ?_
  ring

variable [Nontrivial V]

/-- The eight-edge cuts can cross. Only the size of a disjoint family has a limit. -/
theorem five_shore_tours (r : V) (hg : Quartic g) (hc : ∃ k, Proper g k) (hG : Girth g 6)
    (h8 : ∀ A : Finset V, 4 ≤ A.card → 4 ≤ Aᶜ.card → 8 ≤ (border g A).card)
    (h5 : ∀ F : Finset (Finset V), (F : Set (Finset V)).PairwiseDisjoint id →
      (∀ A ∈ F, 4 ≤ A.card ∧ 4 ≤ Aᶜ.card ∧ (border g A).card = 8) → F.card ≤ 5) :
    SubtourFeasible (graphPoint 4 g) ∧
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤
        (1397/1048 - 13/(1048 * Fintype.card V)) * objective c (graphPoint 4 g) := by
  have ratio : (1397/1048 - 13/(1048 * Fintype.card V) : ℝ) =
      1 + 2*(349/2096 - 13/(2096 * Fintype.card V)) := by ring
  rw [ratio]
  exact coloring_tours (a := 26/131) r hg (hG.loopless (by decide)) hc
    (by norm_num) (by norm_num) (fun [_] => eight_price hg hG h8 h5)

/-- The bipartition supplies the four colors. -/
theorem bipartite_five_shores (r : V) (hg : Quartic g) {z : V → Bool}
    (hz : ∀ e, z (g e).1 ≠ z (g e).2) (hG : Girth g 6)
    (h8 : ∀ A : Finset V, 4 ≤ A.card → 4 ≤ Aᶜ.card → 8 ≤ (border g A).card)
    (h5 : ∀ F : Finset (Finset V), (F : Set (Finset V)).PairwiseDisjoint id →
      (∀ A ∈ F, 4 ≤ A.card ∧ 4 ≤ Aᶜ.card ∧ (border g A).card = 8) → F.card ≤ 5) :
    SubtourFeasible (graphPoint 4 g) ∧
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤
        (1397/1048 - 13/(1048 * Fintype.card V)) * objective c (graphPoint 4 g) := by
  exact five_shore_tours r hg (OddRing.exists_proper hz hg.degree) hG h8 h5

#print axioms eight_price
#print axioms five_shore_tours
#print axioms bipartite_five_shores


end
end RailBridge.FactorSwap
