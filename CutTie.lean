import TourCutParity
import TourSeparator

/-!
# An exact choice of the price of a cut

Start with a cheapest tour with two crossings.
A ratio of cost differences to count differences gives the cut price.
-/

namespace TourHull
open Finset FractionalCuts TSPRealTours CutObjectives HalfCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Two tours give a linear lower bound on tour cost as a function of the cut weight. -/
theorem cut_price_pair (r : V) (S : Finset V) (hs : large S) (c : V → V → ℝ) :
    ∃ u ∈ points r, ∃ v ∈ points r, cutWeight u S = 2 ∧ 4 ≤ cutWeight v S ∧
      ∀ z ∈ points r,
        (cutWeight v S - cutWeight z S) * objective c u +
        (cutWeight z S - 2) * objective c v ≤ (cutWeight v S - 2) * objective c z := by
  obtain ⟨⟨a, ha, ha2⟩, ⟨b, hb, hb4⟩⟩ := cut_two_and_four r S hs
  obtain ⟨u, ⟨hu, hu2⟩, hmin⟩ := Set.exists_min_image _ (objective c)
    ((points_finite r).sep (fun x => cutWeight x S = 2)) ⟨a, ha, ha2⟩
  let saving := fun x => (objective c u - objective c x) / (cutWeight x S - 2)
  obtain ⟨v, ⟨hv, hv4⟩, hmax⟩ := Set.exists_max_image _ saving
    ((points_finite r).sep (fun x => 4 ≤ cutWeight x S)) ⟨b, hb, hb4.ge⟩
  refine ⟨u, hu, v, hv, hu2, hv4, ?_⟩
  intro z hz
  obtain ⟨k, hk, hw⟩ := point_cut_even hz hs
  by_cases h : k = 1
  · have h2 : cutWeight z S = 2 := by simp [hw, h]
    rw [h2, sub_self, zero_mul, add_zero]
    exact mul_le_mul_of_nonneg_left (hmin z ⟨hz, h2⟩) (by linarith)
  have h4 : 4 ≤ cutWeight z S := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    linarith
  have he := (div_le_div_iff₀ (by linarith : 0 < cutWeight z S - 2)
    (by linarith : 0 < cutWeight v S - 2)).mp (hmax z ⟨hz, h4⟩)
  linarith only [he]

/-- The same linear bound holds on the convex hull for each symmetric cost. -/
theorem pair_at_average {r : V} {x : V → V → ℝ} (hx : x ∈ convexHull ℝ (points r))
    (hsx : ∀ i j, x i j = x j i) {S : Finset V} (hs : large S)
    (c : V → V → ℝ) (hc : ∀ i j, c i j = c j i) :
    ∃ u ∈ points r, ∃ v ∈ points r, cutWeight u S = 2 ∧ 4 ≤ cutWeight v S ∧
      (cutWeight v S - cutWeight x S) * objective c u +
      (cutWeight x S - 2) * objective c v ≤ (cutWeight v S - 2) * objective c x := by
  obtain ⟨u, hu, v, hv, h2, h4, hlo⟩ := cut_price_pair r S hs c
  refine ⟨u, hu, v, hv, h2, h4, ?_⟩
  let d := fun i j => (cutWeight v S - 2) * c i j +
    (objective c u - objective c v) * delta S i j
  have hd (i j) : d i j = d j i := by unfold d; rw [hc, delta_symm]
  obtain ⟨l, hl, he⟩ := tour_at_most_average hx d hd
  have hn : 3 ≤ Fintype.card V := by
    rw [← card_add_card_compl S]
    exact le_trans (by decide : 3 ≤ 2 + 2) (Nat.add_le_add hs.1 hs.2)
  obtain ⟨z, hz, ho⟩ := mem_of_tour hn hl
  rw [← ho d hd] at he
  unfold d at he
  rw [objective_add, objective_mul, objective_mul, objective_delta hz.1.symm,
    objective_add, objective_mul, objective_mul, objective_delta hsx] at he
  linarith only [hlo z hz, he]

private theorem integer_tour_cost {r : V} {x : V → V → ℝ} (hx : x ∈ points r)
    (c : V → V → ℕ) (hc : ∀ i j, c i j = c j i) :
    ∃ k : ℕ, objective (fun i j => (c i j : ℝ)) x = k := by
  obtain ⟨l, -, ho⟩ := hx.2.2
  rw [ho _ (fun i j => by rw [hc])]
  suffices ∀ a, ∃ k : ℕ, pathCost (fun i j => (c i j : ℝ)) a l r = k from this r
  clear ho
  induction l with
  | nil => exact fun a => ⟨c a r, rfl⟩
  | cons b l ih =>
    intro a
    obtain ⟨k, hk⟩ := ih b
    exact ⟨c a b + k, by rw [pathCost, hk, Nat.cast_add]⟩

/-- A failure at a cut of weight at most four has an integer separator.
Two cheapest tours for the separator have different counts on that cut. -/
theorem separating_cut_tie (r : V) {x : V → V → ℝ} (hx : SubtourFeasible x)
    (S : Finset V) (hs : large S) (hb : cutWeight x S ≤ 4)
    (hf : x ∉ convexHull ℝ (points r)) :
    ∃ d : V → V → ℤ, (∀ i j, d i j = d j i) ∧ (∀ i, d i i = 0) ∧
    ∃ u ∈ points r, ∃ v ∈ points r, cutWeight u S = 2 ∧ 4 ≤ cutWeight v S ∧
      let D := fun i j => (d i j : ℝ)
      objective D u = objective D v ∧ (∀ z ∈ points r, objective D u ≤ objective D z) ∧
      objective D x < objective D u := by
  have hn : 3 ≤ Fintype.card V := by
    rw [← card_add_card_compl S]
    exact le_trans (by decide : 3 ≤ 2 + 2) (Nat.add_le_add hs.1 hs.2)
  have hnot := mt (tour_hull_iff_integer_metrics hn r hx.symm hx.diag_zero hx.row_sum 0).mpr hf
  push_neg at hnot
  obtain ⟨c, hc0, hc, _, _, hgap⟩ := hnot
  let C := fun i j => (c i j : ℝ)
  have hsep (z) (hz : z ∈ points r) : objective C x < objective C z := by
    obtain ⟨l, hl, ho⟩ := hz.2.2
    rw [ho C (fun i j => by simp [C, hc i j])]
    exact hgap l hl
  obtain ⟨u, hu, v, hv, h2, h4, hlo⟩ := cut_price_pair r S hs C
  obtain ⟨m, hm⟩ := integer_tour_cost hu c hc
  obtain ⟨n, hn'⟩ := integer_tour_cost hv c hc
  obtain ⟨k, _, hk⟩ := point_cut_even hv hs
  let d (i j : V) : ℤ := (2 * k - 2 : ℤ) * c i j +
    ((m : ℤ) - n) * if decide (i ∈ S) ≠ decide (j ∈ S) then 1 else 0
  have hd (i j) : d i j = d j i := by
    unfold d
    simp only [hc i j, ne_comm (a := decide (i ∈ S))]
  refine ⟨d, hd, fun i => by simp [d, hc0], u, hu, v, hv, h2, h4, ?_⟩
  let D := fun i j => (d i j : ℝ)
  have he : D = fun i j => (cutWeight v S - 2) * C i j +
      (objective C u - objective C v) * delta S i j := by
    funext i j
    unfold D d C delta
    rw [hm, hn', hk]
    push_cast
    rfl
  have hcost (z) (hz : SubtourFeasible z) :
      objective D z = (cutWeight v S - 2) * objective C z +
        (objective C u - objective C v) * cutWeight z S := by
    rw [he, objective_add, objective_mul, objective_mul, objective_delta hz.symm]
  change objective D u = objective D v ∧ (∀ z ∈ points r, objective D u ≤ objective D z) ∧
    objective D x < objective D u
  have ht : objective D u = objective D v := by
    rw [hcost u hu.1, hcost v hv.1, h2]
    ring
  refine ⟨ht, ?_, ?_⟩
  · intro z hz
    rw [hcost u hu.1, hcost z hz.1, h2]
    linarith only [hlo z hz]
  have hpos : 0 < cutWeight v S - 2 := by linarith
  rcases le_total (objective C u) (objective C v) with h | h
  · rw [hcost x hx, hcost u hu.1, h2]
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hsep u hu) hpos)
      (mul_le_mul_of_nonpos_left (hx.subtour S hs.proper.1 hs.proper.2) (sub_nonpos.mpr h))
  · rw [ht, hcost x hx, hcost v hv.1]
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hsep v hv) hpos)
      (mul_le_mul_of_nonneg_left (hb.trans h4) (sub_nonneg.mpr h))

#print axioms separating_cut_tie

#print axioms cut_price_pair
#print axioms pair_at_average

end
end TourHull
