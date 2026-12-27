import FactorContacts.Mixture

/-!
# Eight-edge cuts with no limit on their number

A single proper edge coloring with long two-color cycles suffices.
Every cut with four or more vertices on each side needs at least eight edges.
There is no condition on intersections of these cuts.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {L A : Finset V} {u v : V}
    {k : E → Fin 4} {t : ℕ}

open CycleMixture FractionalCuts TSPRealTours

theorem contact_price [Nonempty V] (hg : Quartic g) (hp : Proper g k) (hG : Girth g 4)
    (h8 : ∀ A : Finset V, 4 ≤ A.card → 4 ≤ Aᶜ.card → 8 ≤ (border g A).card)
    (h10 : LongFactors g k) (D : Finset E) :
    2*(22/57) * (∑ S, cycleWeight g S * (((clusters g (S ∪ D) univ).parts.card : ℝ) - 1)) +
      (1-22/57) * (∑ i, (1/6) * pairExcess g D (factor k i)) ≤
      (151/912 - 151/(912 * Fintype.card V)) * (univ \ D).card := by
  have h := mixture_rate (D := D) (a := 22/57) (b := 151/1824) (q := 9/40)
    hg hG h8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ hr => factor_rate hg hp (hG.loopless (by decide)) h8 h10 hr)
  exact h.trans_eq (by ring)

variable [Nontrivial V]

/-- One coloring suffices, even if the graph has four-cycles in three or four colors. -/
theorem long_factor_tours (r : V) (hg : Quartic g) (hp : Proper g k) (hG : Girth g 4)
    (h8 : ∀ A : Finset V, 4 ≤ A.card → 4 ≤ Aᶜ.card → 8 ≤ (border g A).card)
    (h10 : LongFactors g k) :
    SubtourFeasible (graphPoint 4 g) ∧
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤
        (607/456 - 151/(456 * Fintype.card V)) * objective c (graphPoint 4 g) := by
  have ratio : (607/456 - 151/(456 * Fintype.card V) : ℝ) =
      1 + 2*(151/912 - 151/(912 * Fintype.card V)) := by ring
  rw [ratio]
  have hl := hG.loopless (by decide)
  have ht : ∑ _i : Duo, (1/6 : ℝ) = 1 := by
    rw [sum_const,nsmul_eq_mul,card_univ,duo_card]
    norm_num
  exact ⟨hg.feasible hl,mixture_tours (X := factor k) (p := fun _ => 1/6) (a := 22/57)
    r (quartic_joins hg) (CycleMidpoint.quartic_even hg) (by norm_num) (by norm_num)
    (fun _ => by norm_num) ht (fun i => evenState_of_deg_two (factor_two hl hp i))
    (contact_price hg hp hG h8 h10)⟩

/-- A bipartite graph of girth at least ten supplies both the colors and the length bound. -/
theorem bipartite_eight_cuts (r : V) (hg : Quartic g) {z : V → Bool}
    (hz : ∀ e, z (g e).1 ≠ z (g e).2) (hG : Girth g 10)
    (h8 : ∀ A : Finset V, 4 ≤ A.card → 4 ≤ Aᶜ.card → 8 ≤ (border g A).card) :
    SubtourFeasible (graphPoint 4 g) ∧
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤
        (607/456 - 151/(456 * Fintype.card V)) * objective c (graphPoint 4 g) := by
  obtain ⟨k,hp⟩ := OddRing.exists_proper hz hg.degree
  exact long_factor_tours r hg hp (hG.weaken (by decide)) h8
    (fun i _ => hG.lower (factor_two (hG.loopless (by decide)) hp i))

#print axioms contact_price
#print axioms long_factor_tours
#print axioms bipartite_eight_cuts

end
end RailBridge.FactorSwap
