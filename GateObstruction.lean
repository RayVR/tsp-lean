import GateWidth
import GatePrice
import GateCharge
import GateRoute

/-!
# A positive metric that separates complementary 2-factors

The half-integral point and a tour each cost 1290.
For complementary 2-factors, add double repairs to connect each color.
The mean cost of the two walks is 1729 or more before shortcuts.
The four-thirds budget is 1720.
-/

namespace GateRing
open Finset RailBridge FractionalCuts CutObjectives TSPRealTours

theorem factors_exist : ∃ T, Factor T ∧ Factor Tᶜ := by
  obtain ⟨U,hU,_⟩ := Join.factor_price (h := 2) (by decide) loopless regular four_cut (fun _ => 0)
  refine ⟨U,hU,fun q => ?_⟩
  have h := sum_add_sum_compl U (fun e => q (edge e).1 + q (edge e).2)
  rw [hU q, regular q] at h
  omega

theorem half_integral (i j : V) :
    ∃ m : ℕ, 2 * graphPoint 4 edge i j = (m : ℝ) := by
  let n : E → ℕ := fun e =>
    (if i = (edge e).1 ∧ j = (edge e).2 then 1 else 0) +
    (if i = (edge e).2 ∧ j = (edge e).1 then 1 else 0)
  have he (e : E) : edgeInd (edge e).1 (edge e).2 i j = (n e : ℝ) := by
    simp [n, edgeInd, apply_ite Nat.cast]
  refine ⟨∑ e, n e, ?_⟩
  simp only [graphPoint, he, Nat.cast_sum]
  norm_num
  ring

noncomputable def cost (e : E) : ℝ := charge (edge e).1 (edge e).2

private theorem cost_set (H : Finset E) :
    ∑ e ∈ H, cost e = H.card + 9 * (∑ e ∈ H, price e : ℕ) := by
  simp [cost, edge_charge, sum_add_distrib, mul_sum, Nat.cast_sum]

theorem cost_total : ∑ e, cost e = 2580 := by
  rw [cost_set, total_prices.1]
  norm_num [E, I]

theorem point_value : objective charge (graphPoint 4 edge) = 1290 := by
  rw [graphPoint_cost _ _ _ charge_symm]
  change 2 / (↑(4 : ℕ) : ℝ) * ∑ e, cost e = 1290
  rw [cost_total]
  norm_num

theorem repair_lower {T H : Finset E} (hf : Factor T) (ht : Connected edge (T ∪ H))
    (hb : Connected edge (Tᶜ ∪ H)) : 439 ≤ ∑ e ∈ H, cost e := by
  obtain ⟨hw,_,hn⟩ := factors_lower hf ht hb
  have hp : (48 : ℝ) ≤ ↑(∑ e ∈ H, price e) := by exact_mod_cast hw
  have hk : (7 : ℝ) ≤ H.card := by exact_mod_cast hn
  rw [cost_set]
  linarith

theorem average_lower {T A B : Finset E} (hf : Factor T) (ha : Connected edge (T ∪ A))
    (hb : Connected edge (Tᶜ ∪ B)) :
    1729 ≤ ((∑ e ∈ T, cost e) + 2 * (∑ e ∈ A, cost e) +
      ((∑ e ∈ Tᶜ, cost e) + 2 * (∑ e ∈ B, cost e))) / 2 := by
  have h := repair_lower (H := A ∪ B) hf
    (connected_mono ha (union_subset_union (Subset.refl _) subset_union_left))
    (connected_mono hb (union_subset_union (Subset.refl _) subset_union_right))
  have hi : 0 ≤ ∑ e ∈ A ∩ B, cost e :=
    sum_nonneg fun e _ => (charge_pos (loopless e)).le
  have hsum := sum_union_inter (s₁ := A) (s₂ := B) (f := cost)
  have ht := (sum_add_sum_compl T cost).trans cost_total
  linarith

theorem bipartite_obstruction :
    Fintype.card V = 48 ∧ (∃ f : V → Bool, ∀ e, f (edge e).1 ≠ f (edge e).2) ∧
    (∀ q : V → ℕ, ∑ e, (q (edge e).1 + q (edge e).2) = 4 * ∑ v, q v) ∧
    (∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary edge f) ∧
    (∀ u v, charge u v = charge v u) ∧ (∀ u, charge u u = 0) ∧
    (∀ u v, u ≠ v → 0 < charge u v) ∧
    (∀ u v z, charge u z ≤ charge u v + charge v z) ∧
    SubtourFeasible (graphPoint 4 edge) ∧ objective charge (graphPoint 4 edge) = 1290 ∧
    (∀ z, SubtourFeasible z → 1290 ≤ objective charge z) ∧
    IsTour (0,2) route ∧ pathCost charge (0,2) route (0,2) = 1290 ∧
    (∀ (r : V) l, IsTour r l → 1290 ≤ pathCost charge r l r) ∧
    ∀ T A B : Finset E, Factor T → Connected edge (T ∪ A) → Connected edge (Tᶜ ∪ B) →
      4 / 3 * objective charge (graphPoint 4 edge) <
        ((∑ e ∈ T, cost e) + 2 * (∑ e ∈ A, cost e) +
          ((∑ e ∈ Tᶜ, cost e) + 2 * (∑ e ∈ B, cost e))) / 2 := by
  refine ⟨by decide, bipartite, regular, four_cut, charge_symm, charge_diag,
    fun _ _ h => charge_pos h, charge_triangle,
    graphPoint_feasible _ (by decide) _ loopless regular four_cut, point_value,
    fun _ h => charge_lower h, route_tour, route_cost (fun _ _ => rfl), ?_, ?_⟩
  · intro r l hl
    obtain ⟨z,hz,_,hcost⟩ := tour_point hl
    rw [← hcost charge charge_symm]
    exact charge_lower hz
  · intro T A B hf ha hb
    rw [point_value]
    exact lt_of_lt_of_le (by norm_num : (4 : ℝ) / 3 * 1290 < 1729) (average_lower hf ha hb)

#print axioms factors_exist
#print axioms half_integral
#print axioms repair_lower
#print axioms average_lower
#print axioms bipartite_obstruction

end GateRing
