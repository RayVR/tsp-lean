import StableWeights
import LongGraphTour

/-!
# Metric tour bounds for real edge tables on `planeFourGraph`

Let `H` be a finite simple graph of degree four with the long-cut bound.
Each cut of `H` has an even number of cut edges.
Thus, each cut with two or more vertices on each side has six or more cut edges.
A symmetric real table has row sum `2`, weight `1 / 3` or more on each edge of `H`, and zero on all other entries.
This table obeys `SubtourFeasible`.
On `planeFourGraph`, edge weights from `10 / 23` to `2 / 3` give a metric tour of cost `(4 / 3) * objective c x` or less.
-/

namespace PlaneWeights

open Finset FractionalCuts CutParityLaw StableWeights LongGraphTour TSPRealTours
open scoped BigOperators

noncomputable section

section General

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem even_card_of_swap_closed {α : Type*} [DecidableEq α] :
    ∀ T : Finset (α × α),
      (∀ p ∈ T, p.swap ∈ T) →
      (∀ p ∈ T, p.1 ≠ p.2) →
      Even T.card := by
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
    intro hswap hne
    by_cases hT : T = ∅
    · subst hT
      exact ⟨0, rfl⟩
    · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hT
      have hpswap_ne : p.swap ≠ p := fun h => hne p hp (congrArg Prod.fst h).symm
      have hpswap_mem : p.swap ∈ T.erase p := mem_erase.mpr ⟨hpswap_ne, hswap p hp⟩
      let T' : Finset (α × α) := (T.erase p).erase p.swap
      have hsub : T' ⊂ T :=
        (erase_subset p.swap (T.erase p)).trans_ssubset (erase_ssubset hp)
      have hT'swap : ∀ q ∈ T', q.swap ∈ T' := by
        intro q hq
        have hq1 : q ≠ p.swap := (mem_erase.mp hq).1
        have hq2 : q ≠ p := (mem_erase.mp (mem_erase.mp hq).2).1
        have hqT : q ∈ T := (mem_erase.mp (mem_erase.mp hq).2).2
        refine mem_erase.mpr ⟨fun h => hq2 ?_, mem_erase.mpr ⟨fun h => hq1 ?_, hswap q hqT⟩⟩
        · simpa using congrArg Prod.swap h
        · simpa using congrArg Prod.swap h
      have hT'ne : ∀ q ∈ T', q.1 ≠ q.2 := fun q hq => hne q (hsub.subset hq)
      obtain ⟨k, hk⟩ := ih T' hsub hT'swap hT'ne
      have hcard1 : (T.erase p).card = T'.card + 1 :=
        (card_erase_add_one hpswap_mem).symm
      have hcard2 : T.card = (T.erase p).card + 1 :=
        (card_erase_add_one hp).symm
      refine ⟨k + 1, ?_⟩
      omega

/-- In a finite simple 4-regular graph, each cut has an even number of cut edges. -/
theorem even_cut_edges_of_four_regular {H : SimpleGraph V} [DecidableRel H.Adj]
    (hreg : H.IsRegularOfDegree 4) (S : Finset V) :
    Even ((S ×ˢ Sᶜ).filter fun p => H.Adj p.1 p.2).card := by
  have hdeg : (∑ u ∈ S, ∑ v ∈ (univ : Finset V), if H.Adj u v then 1 else 0) = 4 * S.card := by
    have hrow : ∀ u ∈ S, (∑ v ∈ (univ : Finset V), if H.Adj u v then 1 else 0) = 4 := by
      intro u _
      rw [← card_filter]
      have hf : (univ.filter fun v => H.Adj u v) = H.neighborFinset u := by
        ext v
        simp [SimpleGraph.mem_neighborFinset]
      rw [hf, SimpleGraph.card_neighborFinset_eq_degree]
      exact hreg u
    rw [sum_congr rfl hrow, sum_const, smul_eq_mul, mul_comm]
  have hsplit :
      (∑ u ∈ S, ∑ v ∈ (univ : Finset V), if H.Adj u v then 1 else 0) =
        ((S ×ˢ S).filter fun p => H.Adj p.1 p.2).card +
          ((S ×ˢ Sᶜ).filter fun p => H.Adj p.1 p.2).card := by
    rw [card_filter, card_filter, sum_product, sum_product, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    exact (sum_add_sum_compl S (fun v => if H.Adj u v then 1 else 0)).symm
  have heven_int : Even ((S ×ˢ S).filter fun p => H.Adj p.1 p.2).card := by
    refine even_card_of_swap_closed _ ?_ ?_
    · intro p hp
      obtain ⟨hmem, hadj⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp hmem
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, H.symm hadj⟩
    · intro p hp
      exact H.ne_of_adj (mem_filter.mp hp).2
  obtain ⟨k, hk⟩ := heven_int
  refine ⟨2 * S.card - k, ?_⟩
  omega

/-- If `H` obeys the long-cut bound, each cut with two or more vertices on each side has six or more cut edges. -/
theorem six_le_cut_edges_of_long_cuts {H : SimpleGraph V} [DecidableRel H.Adj]
    (hreg : H.IsRegularOfDegree 4)
    (hlong : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      12 ≤ ((S ×ˢ Sᶜ).filter fun p => H.Adj p.1 p.2).card ∨
      2 * S.card < ((S ×ˢ Sᶜ).filter fun p => H.Adj p.1 p.2).card ∨
      2 * Sᶜ.card < ((S ×ˢ Sᶜ).filter fun p => H.Adj p.1 p.2).card)
    {S : Finset V} (hS : 2 ≤ S.card) (hSc : 2 ≤ Sᶜ.card) :
    6 ≤ ((S ×ˢ Sᶜ).filter fun p => H.Adj p.1 p.2).card := by
  obtain ⟨k, hk⟩ := even_cut_edges_of_four_regular hreg S
  rcases hlong S hS hSc with h12 | hSlt | hSclt <;> omega

/-- Let `x` be a symmetric real table with row sum `2` and zero on all pairs that are not edges of `H`.
If each edge of `H` has weight `1 / 3` or more, then `x` obeys `SubtourFeasible`. -/
theorem subtourFeasible_of_four_regular_lower {H : SimpleGraph V} [DecidableRel H.Adj]
    (hreg : H.IsRegularOfDegree 4)
    (hlong : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      12 ≤ ((S ×ˢ Sᶜ).filter fun p => H.Adj p.1 p.2).card ∨
      2 * S.card < ((S ×ˢ Sᶜ).filter fun p => H.Adj p.1 p.2).card ∨
      2 * Sᶜ.card < ((S ×ˢ Sᶜ).filter fun p => H.Adj p.1 p.2).card)
    {x : V → V → ℝ}
    (hsym : ∀ i j, x i j = x j i)
    (hrow : ∀ i, ∑ j : V, x i j = 2)
    (hzero : ∀ i j, ¬ H.Adj i j → x i j = 0)
    (hlower : ∀ i j, H.Adj i j → (1 / 3 : ℝ) ≤ x i j) :
    SubtourFeasible x := by
  have hdiag : ∀ v, x v v = 0 := fun v => hzero v v (H.loopless v)
  have hnonneg : ∀ i j, 0 ≤ x i j := by
    intro i j
    by_cases hadj : H.Adj i j
    · linarith [hlower i j hadj]
    · rw [hzero i j hadj]
  have hdeg : ∀ v, degree x v = 2 := by
    intro v
    unfold degree cutWeight crossWeight
    rw [sum_singleton]
    have hsplit : (∑ w ∈ ({v} : Finset V), x v w) + (∑ w ∈ ({v} : Finset V)ᶜ, x v w) =
        ∑ w : V, x v w := sum_add_sum_compl {v} (fun w => x v w)
    rw [sum_singleton, hdiag v, zero_add, hrow v] at hsplit
    exact hsplit
  refine ⟨hsym, hdiag, hnonneg, hdeg, ?_⟩
  intro U hUne hUuniv
  have hUpos : 0 < U.card := card_pos.mpr hUne
  have hUcpos : 0 < Uᶜ.card := by
    refine card_pos.mpr ?_
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    exact hUuniv (by rw [← compl_compl U, h, compl_empty])
  by_cases h1 : U.card = 1
  · obtain ⟨v, rfl⟩ := card_eq_one.mp h1
    exact le_of_eq (hdeg v).symm
  · by_cases h1c : Uᶜ.card = 1
    · obtain ⟨v, hv⟩ := card_eq_one.mp h1c
      rw [← cutWeight_compl hsym, hv]
      exact le_of_eq (hdeg v).symm
    · have hU2 : 2 ≤ U.card := by omega
      have hUc2 : 2 ≤ Uᶜ.card := by omega
      have h6 : 6 ≤ ((U ×ˢ Uᶜ).filter fun p => H.Adj p.1 p.2).card :=
        six_le_cut_edges_of_long_cuts hreg hlong hU2 hUc2
      have hcut_ge :
          (((U ×ˢ Uᶜ).filter fun p => H.Adj p.1 p.2).card : ℝ) * (1 / 3 : ℝ) ≤
            cutWeight x U := by
        unfold cutWeight
        rw [crossWeight_eq_sum_product]
        calc
          (((U ×ˢ Uᶜ).filter fun p => H.Adj p.1 p.2).card : ℝ) * (1 / 3 : ℝ)
              = ∑ _p ∈ (U ×ˢ Uᶜ).filter (fun p => H.Adj p.1 p.2), (1 / 3 : ℝ) := by
                rw [sum_const, nsmul_eq_mul]
          _ ≤ ∑ p ∈ (U ×ˢ Uᶜ).filter (fun p => H.Adj p.1 p.2), x p.1 p.2 :=
                sum_le_sum fun p hp => hlower p.1 p.2 (mem_filter.mp hp).2
          _ ≤ ∑ p ∈ U ×ˢ Uᶜ, x p.1 p.2 :=
                sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => hnonneg p.1 p.2
      have h6R : (6 : ℝ) ≤ (((U ×ˢ Uᶜ).filter fun p => H.Adj p.1 p.2).card : ℝ) := by
        exact_mod_cast h6
      linarith

/-- Let `H` be a 4-regular graph on `n ≥ 6` vertices with the long-cut bound.
If `1 / 3 ≤ t` and `(n - 6) / (2 * n - 6) ≤ t`, edge weights from `t` to `2 / 3` give the metric tour bound `4 / 3`. -/
theorem tour_four_thirds_of_four_regular_weights (r : V) {H : SimpleGraph V} [DecidableRel H.Adj]
    (hreg : H.IsRegularOfDegree 4)
    (hlong : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      12 ≤ ((S ×ˢ Sᶜ).filter fun p => H.Adj p.1 p.2).card ∨
      2 * S.card < ((S ×ˢ Sᶜ).filter fun p => H.Adj p.1 p.2).card ∨
      2 * Sᶜ.card < ((S ×ˢ Sᶜ).filter fun p => H.Adj p.1 p.2).card)
    (hn : 6 ≤ Fintype.card V)
    {t : ℝ} (ht_third : (1 / 3 : ℝ) ≤ t)
    (ht_ge : ((Fintype.card V : ℝ) - 6) / (2 * (Fintype.card V : ℝ) - 6) ≤ t)
    {x c : V → V → ℝ}
    (hsym : ∀ i j, x i j = x j i)
    (hrow : ∀ i, ∑ j : V, x i j = 2)
    (hzero : ∀ i j, ¬ H.Adj i j → x i j = 0)
    (hlower : ∀ i j, H.Adj i j → t ≤ x i j)
    (hupper : ∀ i j, H.Adj i j → x i j ≤ 2 / 3)
    (hc : ∀ i j, c i j = c j i)
    (h0 : ∀ i, c i i = 0)
    (htri : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ (4 / 3 : ℝ) * objective c x := by
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hx : SubtourFeasible x :=
    subtourFeasible_of_four_regular_lower hreg hlong hsym hrow hzero
      (fun i j hadj => ht_third.trans (hlower i j hadj))
  have hlight : ∀ i j, x i j ≤ 2 / 3 := by
    intro i j
    by_cases hadj : H.Adj i j
    · exact hupper i j hadj
    · rw [hzero i j hadj]
      norm_num
  have ht_pos : 0 < t := by linarith
  exact tour_four_thirds_of_stable_weights r hreg hlong hn ht_pos ht_ge hx hlight hzero hlower
    hc h0 htri

end General

section PlaneFourApplication

/-- Let `x` be a symmetric real table with row sum `2` and zero on all pairs that are not edges of `planeFourGraph`.
If each edge of `planeFourGraph` has weight `1 / 3` or more, then `x` obeys `SubtourFeasible`. -/
theorem planeFourGraph_subtourFeasible
    {x : (Bool × Fin 13) → (Bool × Fin 13) → ℝ}
    (hsym : ∀ i j, x i j = x j i)
    (hrow : ∀ i, ∑ j : Bool × Fin 13, x i j = 2)
    (hzero : ∀ i j, ¬ planeFourGraph.Adj i j → x i j = 0)
    (hlower : ∀ i j, planeFourGraph.Adj i j → (1 / 3 : ℝ) ≤ x i j) :
    SubtourFeasible x :=
  subtourFeasible_of_four_regular_lower planeFourGraph_isRegularOfDegree planeFourGraph_long_cuts
    hsym hrow hzero hlower

/-- Let `x` be a symmetric real table with row sum `2` and zero on all pairs that are not edges of `planeFourGraph`.
If each edge of `planeFourGraph` has weight from `10 / 23` to `2 / 3`, `x` gives a metric tour of cost `(4 / 3) * objective c x` or less. -/
theorem planeFourGraph_tour_four_thirds
    (r : Bool × Fin 13)
    {x c : (Bool × Fin 13) → (Bool × Fin 13) → ℝ}
    (hsym : ∀ i j, x i j = x j i)
    (hrow : ∀ i, ∑ j : Bool × Fin 13, x i j = 2)
    (hzero : ∀ i j, ¬ planeFourGraph.Adj i j → x i j = 0)
    (hlower : ∀ i j, planeFourGraph.Adj i j → (10 / 23 : ℝ) ≤ x i j)
    (hupper : ∀ i j, planeFourGraph.Adj i j → x i j ≤ 2 / 3)
    (hc : ∀ i j, c i j = c j i)
    (h0 : ∀ i, c i i = 0)
    (htri : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ (4 / 3 : ℝ) * objective c x := by
  obtain ⟨hn, hreg, hlong⟩ := planeFourGraph_hypotheses
  have ht_third : (1 / 3 : ℝ) ≤ 10 / 23 := by norm_num
  have ht_ge :
      ((Fintype.card (Bool × Fin 13) : ℝ) - 6) / (2 * (Fintype.card (Bool × Fin 13) : ℝ) - 6) ≤
        10 / 23 := by
    rw [planeFourGraph_card]
    norm_num
  exact tour_four_thirds_of_four_regular_weights r hreg hlong hn ht_third ht_ge
    hsym hrow hzero hlower hupper hc h0 htri

end PlaneFourApplication

#print axioms even_cut_edges_of_four_regular
#print axioms six_le_cut_edges_of_long_cuts
#print axioms subtourFeasible_of_four_regular_lower
#print axioms tour_four_thirds_of_four_regular_weights
#print axioms planeFourGraph_subtourFeasible
#print axioms planeFourGraph_tour_four_thirds

end

end PlaneWeights
