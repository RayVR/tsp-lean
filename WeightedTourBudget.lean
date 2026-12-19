import CutObjectives
import ParityCharacter
import MetricSplit
import MetricThreeHalves

/-!
# A metric tour budget from weighted cuts

Scale each edge to weight `2 * a i / (3 / 2 - 1 / n)`.
The cut condition gives a feasible subtour point at no additional metric cost.
The factor in the metric tour bound cancels the denominator.
-/

namespace RailBridge

open Finset FractionalCuts CutObjectives

noncomputable section

/-- A minimum weighted cut of `3 / 2 - 1 / n` gives the metric tour budget `fun i => 2 * a i`. -/
theorem weighted_tour_budget {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (g : E → V × V) (r : V) (hn : 3 ≤ Fintype.card V)
    (hg : ∀ i, (g i).1 ≠ (g i).2) (a : E → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hcut : ∀ f : V → Bool, (∃ i j, f i ≠ f j) →
      (3 : ℝ) / 2 - 1 / (Fintype.card V : ℝ) ≤
        ∑ i, if f (g i).1 ≠ f (g i).2 then a i else 0) :
    TourBudget g r (fun i => 2 * a i) := by
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let α : ℝ := (3 : ℝ) / 2 - 1 / (Fintype.card V : ℝ)
  have hinv : 1 / (Fintype.card V : ℝ) ≤ (1 : ℝ) / 3 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
  have hα : 0 < α := by dsimp only [α]; linarith
  let b : E → ℝ := fun i => 2 * a i / α
  have hb : ∀ i, 0 ≤ b i := fun i =>
    div_nonneg (mul_nonneg (by norm_num) (ha i)) hα.le
  let w (u v : V) := ∑ i, b i * edgeInd (g i).1 (g i).2 u v
  have ws (u v) : w u v = w v u :=
    sum_congr rfl fun i _ => by rw [edgeInd_symm]
  have wd (u) : w u u = 0 :=
    sum_eq_zero fun i _ => by rw [edgeInd_diag_zero (hg i) u, mul_zero]
  have wp (u v) : 0 ≤ w u v :=
    sum_nonneg fun i _ => mul_nonneg (hb i) (edgeInd_nonneg _ _ _ _)
  have wprice (c : V → V → ℝ) (cs : ∀ u v, c u v = c v u) :
      objective c w = ∑ i, b i * c (g i).1 (g i).2 := by
    rw [objective_comm, objective_sum c univ
      (fun i u v => b i * edgeInd (g i).1 (g i).2 u v)]
    exact sum_congr rfl fun i _ => by
      rw [objective_mul c (edgeInd (g i).1 (g i).2), objective_edge_value cs]
  have hwcut : ∀ U : Finset V, U.Nonempty → U ≠ univ → 2 ≤ cutWeight w U := by
    intro U hUne hUproper
    obtain ⟨u, hu⟩ := hUne
    obtain ⟨v, hv⟩ := not_forall.mp (fun hall => hUproper (eq_univ_of_forall hall))
    have hnc : ∃ p q, decide (p ∈ U) ≠ decide (q ∈ U) := ⟨u, v, by simp [hu, hv]⟩
    have hc : α ≤ ∑ i, if decide ((g i).1 ∈ U) ≠ decide ((g i).2 ∈ U) then a i else 0 :=
      hcut (fun p => decide (p ∈ U)) hnc
    have hscale :
        cutWeight w U =
          (2 / α) * ∑ i, if decide ((g i).1 ∈ U) ≠ decide ((g i).2 ∈ U) then a i else 0 := by
      rw [← objective_delta ws, wprice _ (delta_symm U), mul_sum]
      refine sum_congr rfl fun i _ => ?_
      dsimp only [b,delta]
      split <;> ring
    rw [hscale]
    calc
      (2 : ℝ) = (2 / α) * α := by field_simp [hα.ne']
      _ ≤ (2 / α) * ∑ i, if decide ((g i).1 ∈ U) ≠ decide ((g i).2 ∈ U) then a i else 0 :=
        mul_le_mul_of_nonneg_left hc (by positivity)
  obtain ⟨x, hx, _, hcost⟩ := exists_subtourFeasible_of_cuts ws wd wp hwcut
  intro c hcsym hcdiag _ hctri
  obtain ⟨l, hl, htour⟩ := metric_three_halves hx hn r c hcsym hcdiag hctri
  refine ⟨l, hl, ?_⟩
  have hobj_w : α * objective c w = ∑ i, (2 * a i) * c (g i).1 (g i).2 := by
    rw [wprice _ hcsym, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    dsimp only [b]
    field_simp [hα.ne']
  calc
    TSPRealTours.pathCost c r l r ≤ α * objective c x := htour
    _ ≤ α * objective c w := mul_le_mul_of_nonneg_left (hcost c hcsym hctri) hα.le
    _ = ∑ i, (2 * a i) * c (g i).1 (g i).2 := hobj_w

#print axioms weighted_tour_budget

end
end RailBridge
