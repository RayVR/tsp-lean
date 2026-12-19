import ResidualBound
import GraphCharge
import PlaneFour
import SquareFreeCut

/-!
# Metric tour bounds for 4-regular graphs with long cuts

Let `G` be a simple graph of degree four on `n` vertices with the stated cut bound.
The metric ratio for the half-weight point is at most `4 / 3 - 2 / n` for `n ≥ 6`.
For `n ≤ 11`, the ratio is at most one.
The graph `planeFourGraph` on 26 vertices gives a concrete application.
-/

namespace LongGraphTour

open Finset FractionalCuts CutParityLaw TSPRealTours

noncomputable section

section General

variable {V : Type}

/-- Each entry of `halfGraphPoint G` is `2 / 3` or less. -/
theorem halfGraphPoint_le_two_thirds (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    halfGraphPoint G u v ≤ 2 / 3 := by
  unfold halfGraphPoint
  split_ifs <;> norm_num

variable [Fintype V] [DecidableEq V]

/-- A finite simple 4-regular graph with a vertex `r` has five or more vertices. -/
theorem five_le_card_of_four_regular {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 4) (r : V) :
    5 ≤ Fintype.card V := by
  have hnotmem : r ∉ G.neighborFinset r := by
    simp [SimpleGraph.mem_neighborFinset, G.loopless r]
  have hcard : (insert r (G.neighborFinset r)).card = 5 := by
    rw [card_insert_of_not_mem hnotmem, SimpleGraph.card_neighborFinset_eq_degree, hreg r]
  exact hcard ▸ card_le_univ _

/-- The cut condition gives the metric ratio `4 / 3 - 2 / n` for `n ≥ 6`. -/
theorem four_regular_long_cut_ratio {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn : 6 ≤ Fintype.card V)
    (hreg : G.IsRegularOfDegree 4)
    (hlong : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      12 ≤ ((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2).card ∨
      2 * S.card < ((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2).card ∨
      2 * Sᶜ.card < ((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2).card)
    (r : V) (c : V → V → ℝ)
    (hsym : ∀ i j, c i j = c j i)
    (hz : ∀ i, c i i = 0)
    (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧
      pathCost c r l r ≤
        (4 / 3 - 2 / (Fintype.card V : ℝ)) * objective c (halfGraphPoint G) := by
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hx : SubtourFeasible (halfGraphPoint G) :=
    GraphCharge.four_regular_subtourFeasible hreg hlong
  obtain ⟨l, hl, hcost⟩ := ResidualFactor.tour_of_long_residual r hx
    (halfGraphPoint_le_two_thirds G) 6 hn
    (GraphCharge.four_regular_charge_bound hreg hlong) hsym hz ht
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := by
    exact_mod_cast (show Fintype.card V ≠ 0 by omega)
  have hratio :
      (4 / 3 : ℝ) - ((6 : ℕ) : ℝ) / (3 * Fintype.card V) =
        4 / 3 - 2 / (Fintype.card V : ℝ) := by
    push_cast
    field_simp [hn_ne]
    ring
  rw [hratio] at hcost
  exact ⟨l, hl, hcost⟩

/-- The same cut condition gives ratio one for five to eleven vertices. -/
theorem four_regular_long_cut_small_ratio {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn : Fintype.card V ≤ 11)
    (hreg : G.IsRegularOfDegree 4)
    (hlong : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      12 ≤ ((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2).card ∨
      2 * S.card < ((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2).card ∨
      2 * Sᶜ.card < ((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2).card)
    (r : V) (c : V → V → ℝ)
    (hsym : ∀ i j, c i j = c j i)
    (hz : ∀ i, c i i = 0)
    (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧
      pathCost c r l r ≤ objective c (halfGraphPoint G) := by
  have hn5 : 5 ≤ Fintype.card V := five_le_card_of_four_regular hreg r
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hx : SubtourFeasible (halfGraphPoint G) :=
    GraphCharge.four_regular_subtourFeasible hreg hlong
  have hcut : ∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty →
      RealCheapFactor.HasTwoNeighborsIn (halfGraphPoint G) A →
      RealCheapFactor.HasTwoNeighborsIn (halfGraphPoint G) Aᶜ →
      Fintype.card V ≤ A.card ∧
        12 ≤ cutWeight (fun i j => halfGraphPoint G i j / (1 - halfGraphPoint G i j)) A := by
    intro A hA hAc hNA hNAc
    have hA6 : 6 ≤ A.card :=
      (GraphCharge.four_regular_charge_bound hreg hlong A hA hAc hNA hNAc).1
    have hAc6 : 6 ≤ Aᶜ.card :=
      (GraphCharge.four_regular_charge_bound hreg hlong Aᶜ hAc
        (by simpa [compl_compl] using hA) hNAc (by simpa [compl_compl] using hNA)).1
    have htot := card_add_card_compl A
    omega
  obtain ⟨l, hl, hcost⟩ := ResidualFactor.tour_of_long_residual r hx
    (halfGraphPoint_le_two_thirds G) (Fintype.card V) le_rfl hcut hsym hz ht
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := by
    exact_mod_cast (show Fintype.card V ≠ 0 by omega)
  have hratio : (4 / 3 : ℝ) - (Fintype.card V : ℝ) / (3 * Fintype.card V) = 1 := by
    field_simp [hn_ne]
    ring
  rw [hratio, one_mul] at hcost
  exact ⟨l, hl, hcost⟩

end General

section PlaneFourApplication

/-- The graph `planeFourGraph` obeys the edge-count long-cut bound. -/
theorem planeFourGraph_long_cuts :
    ∀ S : Finset (Bool × Fin 13), 2 ≤ S.card → 2 ≤ Sᶜ.card →
      12 ≤ ((S ×ˢ Sᶜ).filter fun p => planeFourGraph.Adj p.1 p.2).card ∨
      2 * S.card < ((S ×ˢ Sᶜ).filter fun p => planeFourGraph.Adj p.1 p.2).card ∨
      2 * Sᶜ.card < ((S ×ˢ Sᶜ).filter fun p => planeFourGraph.Adj p.1 p.2).card :=
  square_free_bipartite_long_cuts
    (le_of_eq planeFourGraph_card)
    planeFourGraph_isRegularOfDegree
    planeFourGraph_bipartite
    (fun u₁ u₂ v₁ v₂ hu hv h11 h12 h21 h22 =>
      planeFourGraph_no_square u₁ v₁ u₂ v₂ h11 (planeFourGraph.symm h21) h22
        (planeFourGraph.symm h12) hu hv)

/-- The graph `planeFourGraph` obeys all hypotheses of `four_regular_long_cut_ratio`. -/
theorem planeFourGraph_hypotheses :
    6 ≤ Fintype.card (Bool × Fin 13) ∧
    planeFourGraph.IsRegularOfDegree 4 ∧
    (∀ S : Finset (Bool × Fin 13), 2 ≤ S.card → 2 ≤ Sᶜ.card →
      12 ≤ ((S ×ˢ Sᶜ).filter fun p => planeFourGraph.Adj p.1 p.2).card ∨
      2 * S.card < ((S ×ˢ Sᶜ).filter fun p => planeFourGraph.Adj p.1 p.2).card ∨
      2 * Sᶜ.card < ((S ×ˢ Sᶜ).filter fun p => planeFourGraph.Adj p.1 p.2).card) :=
  ⟨by rw [planeFourGraph_card]; decide, planeFourGraph_isRegularOfDegree, planeFourGraph_long_cuts⟩

/-- The half-integral point of `planeFourGraph` gives a metric tour of ratio `49 / 39` or less. -/
theorem planeFourGraph_tour_ratio
    (r : Bool × Fin 13) (c : (Bool × Fin 13) → (Bool × Fin 13) → ℝ)
    (hsym : ∀ i j, c i j = c j i)
    (hz : ∀ i, c i i = 0)
    (ht : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧
      pathCost c r l r ≤ (49 / 39 : ℝ) * objective c (halfGraphPoint planeFourGraph) := by
  obtain ⟨hn, hreg, hlong⟩ := planeFourGraph_hypotheses
  obtain ⟨l, hl, hcost⟩ := four_regular_long_cut_ratio hn hreg hlong r c hsym hz ht
  rw [planeFourGraph_card] at hcost
  norm_num at hcost
  exact ⟨l, hl, hcost⟩

end PlaneFourApplication

#print axioms halfGraphPoint_le_two_thirds
#print axioms five_le_card_of_four_regular
#print axioms four_regular_long_cut_ratio
#print axioms four_regular_long_cut_small_ratio
#print axioms planeFourGraph_long_cuts
#print axioms planeFourGraph_hypotheses
#print axioms planeFourGraph_tour_ratio

end

end LongGraphTour
