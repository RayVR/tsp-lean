import BipartiteRatio
import RealCheapFactor

/-!
# Cut size and price weight bounds for 4-regular graphs

Let `G` be a finite simple graph of degree four with the stated cut bound.
An edge weight of one half gives a subtour point.
If each vertex has two internal neighbors, the cut uses at most two edges at each vertex.
Thus each such cut has twelve or more edges and six or more vertices on each side.
-/

namespace GraphCharge

open Finset FractionalCuts CutParityLaw

noncomputable section

section Feasibility

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The edge-count long-cut bound gives the cut-weight long-cut bound for `halfGraphPoint G`. -/
theorem halfGraphPoint_longCuts {G : SimpleGraph V} [DecidableRel G.Adj]
    (hlong : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      12 ≤ ((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2).card ∨
      2 * S.card < ((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2).card ∨
      2 * Sᶜ.card < ((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2).card) :
    ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      6 ≤ cutWeight (halfGraphPoint G) S ∨
      (S.card : ℝ) < cutWeight (halfGraphPoint G) S ∨
      (Sᶜ.card : ℝ) < cutWeight (halfGraphPoint G) S := by
  intro S hS hSc
  rw [halfGraphPoint_cutWeight]
  rcases hlong S hS hSc with h12 | hSlt | hSclt
  · left
    have hR : (12 : ℝ) ≤ (((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2).card : ℝ) := by
      exact_mod_cast h12
    linarith
  · right
    left
    have hR : 2 * (S.card : ℝ) < (((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2).card : ℝ) := by
      exact_mod_cast hSlt
    linarith
  · right
    right
    have hR : 2 * (Sᶜ.card : ℝ) < (((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2).card : ℝ) := by
      exact_mod_cast hSclt
    linarith

/-- A 4-regular simple graph with the edge-count long-cut bound gives a `SubtourFeasible`
half-integral point. -/
theorem four_regular_subtourFeasible {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 4)
    (hlong : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      12 ≤ ((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2).card ∨
      2 * S.card < ((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2).card ∨
      2 * Sᶜ.card < ((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2).card) :
    SubtourFeasible (halfGraphPoint G) :=
  halfGraphPoint_subtourFeasible hreg (halfGraphPoint_longCuts hlong)

end Feasibility

section Combinatorial

variable {V : Type}

/-- An entry of `halfGraphPoint G` is not equal to zero if and only if the pair is an edge
of `G`. -/
theorem halfGraphPoint_ne_zero_iff_adj {G : SimpleGraph V} [DecidableRel G.Adj] (u v : V) :
    halfGraphPoint G u v ≠ 0 ↔ G.Adj u v := by
  unfold halfGraphPoint
  split_ifs with h
  · constructor
    · intro _
      exact h
    · intro _
      norm_num
  · simp [h]

variable [DecidableEq V]

/-- A nonempty set that obeys `RealCheapFactor.HasTwoNeighborsIn` has three or more vertices. -/
theorem three_le_card_of_hasTwoNeighborsIn {x : V → V → ℝ} {A : Finset V}
    (hA : A.Nonempty) (hNA : RealCheapFactor.HasTwoNeighborsIn x A) :
    3 ≤ A.card := by
  obtain ⟨u, hu⟩ := hA
  obtain ⟨v, hv, w, hw, hvu, hwu, hvw, _, _⟩ := hNA u hu
  have hsub : ({u, v, w} : Finset V) ⊆ A := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact hu
    · exact hv
    · exact hw
  have hcard : ({u, v, w} : Finset V).card = 3 := by
    simp [hvu.symm, hwu.symm, hvw]
  exact hcard ▸ card_le_card hsub

variable [Fintype V]

/-- In a 4-regular graph, a vertex with two internal neighbors in `A` has a maximum of two
neighbors in `Aᶜ`. -/
theorem vertex_cut_edges_le_two {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 4) {A : Finset V}
    (hNA : RealCheapFactor.HasTwoNeighborsIn (halfGraphPoint G) A) {u : V} (hu : u ∈ A) :
    (Aᶜ.filter fun v => G.Adj u v).card ≤ 2 := by
  obtain ⟨v, hv, w, hw, _, _, hvw, hxv, hxw⟩ := hNA u hu
  have hadjv : G.Adj u v := (halfGraphPoint_ne_zero_iff_adj u v).mp hxv
  have hadjw : G.Adj u w := (halfGraphPoint_ne_zero_iff_adj u w).mp hxw
  have hin_sub : ({v, w} : Finset V) ⊆ A.filter fun t => G.Adj u t := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact mem_filter.mpr ⟨hv, hadjv⟩
    · exact mem_filter.mpr ⟨hw, hadjw⟩
  have hin_ge : 2 ≤ (A.filter fun t => G.Adj u t).card := by
    simpa [hvw] using card_le_card hin_sub
  have hdisj : Disjoint (A.filter fun t => G.Adj u t) (Aᶜ.filter fun t => G.Adj u t) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    exact (mem_compl.mp (mem_filter.mp ht2).1) (mem_filter.mp ht1).1
  have hunion :
      (A.filter fun t => G.Adj u t) ∪ (Aᶜ.filter fun t => G.Adj u t) = G.neighborFinset u := by
    ext t
    simp only [mem_union, mem_filter, mem_compl, SimpleGraph.mem_neighborFinset]
    by_cases ht : t ∈ A <;> simp [ht]
  have hdeg : (G.neighborFinset u).card = 4 := by
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using hreg u
  have hsplit :
      (A.filter fun t => G.Adj u t).card + (Aᶜ.filter fun t => G.Adj u t).card = 4 := by
    rw [← card_union_of_disjoint hdisj, hunion, hdeg]
  omega

/-- In a 4-regular graph, `RealCheapFactor.HasTwoNeighborsIn` on `A` gives a maximum of
`2 * A.card` cut edges. -/
theorem cut_edges_le_two_mul_card {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 4) {A : Finset V}
    (hNA : RealCheapFactor.HasTwoNeighborsIn (halfGraphPoint G) A) :
    ((A ×ˢ Aᶜ).filter fun p => G.Adj p.1 p.2).card ≤ 2 * A.card := by
  have hsum :
      ((A ×ˢ Aᶜ).filter fun p => G.Adj p.1 p.2).card =
        ∑ u ∈ A, (Aᶜ.filter fun v => G.Adj u v).card := by
    rw [card_filter, sum_product]
    refine sum_congr rfl fun u _ => ?_
    rw [card_filter]
  calc
    ((A ×ˢ Aᶜ).filter fun p => G.Adj p.1 p.2).card
        = ∑ u ∈ A, (Aᶜ.filter fun v => G.Adj u v).card := hsum
    _ ≤ ∑ _u ∈ A, 2 := sum_le_sum fun u hu => vertex_cut_edges_le_two hreg hNA hu
    _ = 2 * A.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- The complement of `A` has the same number of cut edges as `A` in `G`. -/
theorem cut_edges_compl {G : SimpleGraph V} [DecidableRel G.Adj] (A : Finset V) :
    ((Aᶜ ×ˢ Aᶜᶜ).filter fun p => G.Adj p.1 p.2).card =
      ((A ×ˢ Aᶜ).filter fun p => G.Adj p.1 p.2).card := by
  refine card_bij (fun p _ => Prod.swap p) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hmem, hadj⟩ := mem_filter.mp hp
    obtain ⟨h1, h2⟩ := mem_product.mp hmem
    rw [compl_compl] at h2
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, G.symm hadj⟩
  · intro p _ q _ h
    exact Prod.swap_injective h
  · intro q hq
    obtain ⟨hmem, hadj⟩ := mem_filter.mp hq
    obtain ⟨h1, h2⟩ := mem_product.mp hmem
    refine ⟨Prod.swap q, mem_filter.mpr ⟨mem_product.mpr ⟨h2, ?_⟩, G.symm hadj⟩,
      Prod.swap_swap q⟩
    rwa [compl_compl]

/-- Each vertex has two or more neighbors on its side of the cut.
Then `A` has six or more vertices, and the cut has twelve or more edges. -/
theorem combinatorial_cut_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 4)
    (hlong : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      12 ≤ ((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2).card ∨
      2 * S.card < ((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2).card ∨
      2 * Sᶜ.card < ((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2).card)
    (A : Finset V) (hA : A.Nonempty) (hAc : Aᶜ.Nonempty)
    (hNA : RealCheapFactor.HasTwoNeighborsIn (halfGraphPoint G) A)
    (hNAc : RealCheapFactor.HasTwoNeighborsIn (halfGraphPoint G) Aᶜ) :
    6 ≤ A.card ∧ 12 ≤ ((A ×ˢ Aᶜ).filter fun p => G.Adj p.1 p.2).card := by
  have hA3 : 3 ≤ A.card := three_le_card_of_hasTwoNeighborsIn hA hNA
  have hAc3 : 3 ≤ Aᶜ.card := three_le_card_of_hasTwoNeighborsIn hAc hNAc
  have hA2 : 2 ≤ A.card := by omega
  have hAc2 : 2 ≤ Aᶜ.card := by omega
  have hleA : ((A ×ˢ Aᶜ).filter fun p => G.Adj p.1 p.2).card ≤ 2 * A.card :=
    cut_edges_le_two_mul_card hreg hNA
  have hleAc : ((A ×ˢ Aᶜ).filter fun p => G.Adj p.1 p.2).card ≤ 2 * Aᶜ.card := by
    rw [← cut_edges_compl A]
    exact cut_edges_le_two_mul_card hreg hNAc
  have h12 : 12 ≤ ((A ×ˢ Aᶜ).filter fun p => G.Adj p.1 p.2).card := by
    rcases hlong A hA2 hAc2 with h | h | h <;> omega
  exact ⟨by omega, h12⟩

end Combinatorial

section Price

variable {V : Type}

/-- For `x = halfGraphPoint G`, the price entry `x i j / (1 - x i j)` is equal to
`2 * x i j`. -/
theorem halfGraphPoint_price_eq_two_mul (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    halfGraphPoint G i j / (1 - halfGraphPoint G i j) = 2 * halfGraphPoint G i j := by
  unfold halfGraphPoint
  split_ifs <;> norm_num

variable [Fintype V] [DecidableEq V]

/-- The price cut weight of `halfGraphPoint G` is equal to two times its cut weight. -/
theorem cutWeight_price_eq_two_mul (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    cutWeight (fun i j => halfGraphPoint G i j / (1 - halfGraphPoint G i j)) A =
      2 * cutWeight (halfGraphPoint G) A := by
  unfold cutWeight crossWeight
  simp_rw [halfGraphPoint_price_eq_two_mul, ← mul_sum]

/-- The price cut weight of `halfGraphPoint G` is equal to the number of cut edges of `G`. -/
theorem cutWeight_price_eq_cut_edges (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    cutWeight (fun i j => halfGraphPoint G i j / (1 - halfGraphPoint G i j)) A =
      (((A ×ˢ Aᶜ).filter fun p => G.Adj p.1 p.2).card : ℝ) := by
  rw [cutWeight_price_eq_two_mul, halfGraphPoint_cutWeight]
  ring

/-- Let `G` be a simple graph of degree four with the stated cut bound.
Each vertex has two or more neighbors on its side of the cut.
Then `A` has six or more vertices, and its price cut weight is twelve or more. -/
theorem four_regular_charge_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 4)
    (hlong : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      12 ≤ ((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2).card ∨
      2 * S.card < ((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2).card ∨
      2 * Sᶜ.card < ((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2).card)
    (A : Finset V) (hA : A.Nonempty) (hAc : Aᶜ.Nonempty)
    (hNA : RealCheapFactor.HasTwoNeighborsIn (halfGraphPoint G) A)
    (hNAc : RealCheapFactor.HasTwoNeighborsIn (halfGraphPoint G) Aᶜ) :
    6 ≤ A.card ∧
      12 ≤ cutWeight
        (fun i j => halfGraphPoint G i j / (1 - halfGraphPoint G i j)) A := by
  obtain ⟨hcard, hedges⟩ := combinatorial_cut_bound hreg hlong A hA hAc hNA hNAc
  refine ⟨hcard, ?_⟩
  rw [cutWeight_price_eq_cut_edges]
  exact_mod_cast hedges

end Price

#print axioms halfGraphPoint_longCuts
#print axioms four_regular_subtourFeasible
#print axioms three_le_card_of_hasTwoNeighborsIn
#print axioms cut_edges_le_two_mul_card
#print axioms combinatorial_cut_bound
#print axioms halfGraphPoint_price_eq_two_mul
#print axioms cutWeight_price_eq_two_mul
#print axioms cutWeight_price_eq_cut_edges
#print axioms four_regular_charge_bound

end

end GraphCharge
