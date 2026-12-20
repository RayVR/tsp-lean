import MatchingLabels
import CrossDegree
import CrossWidth
import CrossCharge
import CrossPrice
import ParallelProjection

/-!
# A metric obstruction to pairs of perfect matchings

The graph has 50 vertices. Replace each edge by the same positive number of copies.
The uniform subtour point has minimum cost 17650.
Each symmetric difference with a double connector costs 23600 or more.
This estimate applies before metric shortcuts.
-/

namespace RailJunction

open Finset RailBridge FractionalCuts

local instance : DecidableEq Link := inferInstance

def copies (t : ℕ) (e : Link × Fin t) := cross e.1

private theorem same_degree (t : ℕ) (F : City → ℕ) :
    (∑ e, (F (copies t e).1 + F (copies t e).2)) = (4 * t) * ∑ v, F v := by
  rw [Fintype.sum_prod_type]
  simp only [copies, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum]
  rw [cross_regular]
  ring

private theorem same_cut (t : ℕ) (f : City → Bool) (hf : PathSubtour.Nonconstant f) :
    4 * t ≤ boundary (copies t) f := by
  rw [mul_comm]
  refine (Nat.mul_le_mul_left t (cross_width f hf)).trans_eq ?_
  simp only [boundary, Fintype.sum_prod_type, copies, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul, ← mul_sum]

theorem edge_charge (e : Link) :
    charge (cross e).1 (cross e).2 = 1 + 200 * (linkPrice e : ℝ) := by
  rw [charge, if_neg (cross_loopless e), charge_edges]
  push_cast
  ring

theorem half_integral {t : ℕ} (ht : 0 < t) (i j : City) :
    ∃ m : ℕ, 2 * graphPoint (4 * t) (copies t) i j = (m : ℝ) := by
  let n : Link → ℕ := fun e =>
    (if i = (cross e).1 ∧ j = (cross e).2 then 1 else 0) +
    (if i = (cross e).2 ∧ j = (cross e).1 then 1 else 0)
  have he (e : Link) : edgeInd (cross e).1 (cross e).2 i j = (n e : ℝ) := by
    simp [n, edgeInd, apply_ite Nat.cast]
  refine ⟨∑ e, n e, ?_⟩
  rw [graphPoint, Fintype.sum_prod_type, Nat.cast_sum]
  simp only [copies, he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  push_cast
  have htr : (0 : ℝ) < t := by positivity
  field_simp
  ring

theorem matchings_exist (t : ℕ) (ht : 0 < t) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (A : J → Finset (Link × Fin t)),
      (∀ j v, ∃! e, e ∈ A j ∧ ((copies t e).1 = v ∨ (copies t e).2 = v)) ∧
      ∀ e, 4 * t * (univ.filter fun j => e ∈ A j).card = Fintype.card J := by
  have hloop : ∀ e, (copies t e).1 ≠ (copies t e).2 := fun e => cross_loopless e.1
  have hx := graphPoint_feasible _ (by positivity) _ hloop (same_degree t) (same_cut t)
  have he : Even (Fintype.card City) := ⟨25, by decide⟩
  exact (OddMatching.of_subtour hx he).label_cover _ (by positivity) hloop (same_degree t)

theorem point_value {t : ℕ} (ht : 0 < t) :
    objective charge (graphPoint (4 * t) (copies t)) = 17650 := by
  rw [graphPoint_cost _ _ _ charge_symm, Fintype.sum_prod_type]
  simp only [copies, edge_charge, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum]
  have hcard : Fintype.card Link = 100 := by decide +kernel
  rw [sum_add_distrib, sum_const, card_univ, hcard, nsmul_eq_mul, ← mul_sum,
    ← Nat.cast_sum, sum_prices]
  have htp : 0 < (t : ℝ) := by positivity
  push_cast
  field_simp
  ring

theorem pair_lower {t : ℕ} (A B S : Finset (Link × Fin t))
    (ha : ∀ v, ∃! e, e ∈ A ∧ ((copies t e).1 = v ∨ (copies t e).2 = v))
    (hb : ∀ v, ∃! e, e ∈ B ∧ ((copies t e).1 = v ∨ (copies t e).2 = v))
    (hc : Connected (copies t) (symmDiff A B ∪ S)) :
    23600 ≤ (∑ e ∈ symmDiff A B, charge (copies t e).1 (copies t e).2) +
      2 * ∑ e ∈ S, charge (copies t e).1 (copies t e).2 := by
  obtain ⟨A', B', S', ha', hb', hc', hle⟩ :=
    project_coupled cross linkPrice A B S ha hb hc
  have hp := (paid_pair ha' hb' hc').trans hle
  have hreal : (118 : ℝ) ≤ (∑ e ∈ symmDiff A B, (linkPrice e.1 : ℝ)) +
      2 * ∑ e ∈ S, (linkPrice e.1 : ℝ) := by exact_mod_cast hp
  simp only [copies, edge_charge, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  linarith [Nat.cast_nonneg (α := ℝ) (symmDiff A B).card, Nat.cast_nonneg (α := ℝ) S.card]

theorem matching_obstruction (t : ℕ) (ht : 0 < t) :
    Fintype.card City = 50 ∧
    (∀ e, (copies t e).1 ≠ (copies t e).2) ∧
    (∀ F : City → ℕ, (∑ e, (F (copies t e).1 + F (copies t e).2)) = (4 * t) * ∑ v, F v) ∧
    (∀ f : City → Bool, PathSubtour.Nonconstant f → 4 * t ≤ boundary (copies t) f) ∧
    (∀ i j, charge i j = charge j i) ∧ (∀ i, charge i i = 0) ∧
    (∀ i j, i ≠ j → 0 < charge i j) ∧
    (∀ i j k, charge i k ≤ charge i j + charge j k) ∧
    SubtourFeasible (graphPoint (4 * t) (copies t)) ∧
    objective charge (graphPoint (4 * t) (copies t)) = 17650 ∧
    (∀ z, SubtourFeasible z → objective charge (graphPoint (4 * t) (copies t)) ≤ objective charge z) ∧
    ∀ A B S : Finset (Link × Fin t),
    (∀ v, ∃! e, e ∈ A ∧ ((copies t e).1 = v ∨ (copies t e).2 = v)) →
    (∀ v, ∃! e, e ∈ B ∧ ((copies t e).1 = v ∨ (copies t e).2 = v)) →
    Connected (copies t) (symmDiff A B ∪ S) →
    4 / 3 * objective charge (graphPoint (4 * t) (copies t)) <
      (∑ e ∈ symmDiff A B, charge (copies t e).1 (copies t e).2) +
      2 * ∑ e ∈ S, charge (copies t e).1 (copies t e).2 := by
  have hloop : ∀ e, (copies t e).1 ≠ (copies t e).2 := fun e => cross_loopless e.1
  refine ⟨by decide, hloop, same_degree t, same_cut t, charge_symm, charge_diag,
    fun _ _ h => charge_pos h, charge_triangle,
    graphPoint_feasible _ (by positivity) _ hloop (same_degree t) (same_cut t),
    point_value ht, fun _ hz => (point_value ht).trans_le (charge_lower hz), ?_⟩
  intro A B S ha hb hc
  rw [point_value ht]
  exact lt_of_lt_of_le (by norm_num : (4 : ℝ) / 3 * 17650 < 23600)
    (pair_lower A B S ha hb hc)

#print axioms half_integral
#print axioms matchings_exist
#print axioms matching_obstruction

end RailJunction
