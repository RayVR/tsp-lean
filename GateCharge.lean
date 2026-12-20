import GateMetric
import GateFacts

/-!
# Positive prices on all city pairs

The sum of 117 cut costs is two times the metric.
The singleton cuts have coefficient one. The other cuts cost nine times their tariff.
-/

namespace GateRing
open Finset RailBridge CutObjectives FractionalCuts

noncomputable def charge (u v : V) : ℝ :=
  (if u = v then 0 else 1) + (9 / 2 : ℝ) * bill u v

private def shore : V ⊕ Index → Finset V
  | .inl x => univ.filter fun u => u = x
  | .inr i => univ.filter fun u => mark i u

private def coeff : V ⊕ Index → ℕ
  | .inl _ => 1
  | .inr i => 9 * tariff i

private theorem proper : ∀ i, (shore i).Nonempty ∧ shore i ≠ univ := by
  decide +kernel

private theorem twice (u v : V) :
    2 * charge u v = ∑ i, (coeff i : ℝ) * delta (shore i) u v := by
  have hj (i : Index) : delta (shore (.inr i)) u v =
      (jump (mark i u) (mark i v) : ℝ) := by
    simp only [delta, shore, mem_filter, mem_univ, true_and, decide_eq_true_eq, jump]
    split_ifs <;> simp_all
  rw [Fintype.sum_sum_type]
  simp only [hj, coeff, Nat.cast_one, one_mul, Nat.cast_mul, mul_assoc, ← mul_sum]
  have h := fiber_delta_sum (fun x : V => x) u v
  change (∑ i : V, delta (shore (.inl i)) u v) = if u = v then 0 else 2 at h
  rw [h, charge, bill, Nat.cast_sum]
  simp only [Nat.cast_mul]
  split <;> ring

theorem charge_symm (u v : V) : charge u v = charge v u := by
  apply (mul_right_inj' (by norm_num : (2 : ℝ) ≠ 0)).mp
  rw [twice, twice]
  exact sum_congr rfl fun i _ => by rw [delta_symm]

theorem charge_diag (u : V) : charge u u = 0 := by
  simp [charge, bill, jump]

theorem charge_pos {u v : V} (h : u ≠ v) : 0 < charge u v := by
  rw [charge, if_neg h]
  positivity

theorem charge_triangle (u v w : V) : charge u w ≤ charge u v + charge v w := by
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 by norm_num)
  rw [mul_add, twice, twice, twice, ← sum_add_distrib]
  exact sum_le_sum fun i _ => by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (delta_triangle _ _ _ _) (Nat.cast_nonneg _)

theorem charge_lower {z : V → V → ℝ} (hz : SubtourFeasible z) :
    1290 ≤ objective charge z := by
  have hsum : (∑ i, (coeff i : ℝ)) = 1290 := by
    have h : (∑ i, coeff i) = 1290 := by decide +kernel
    exact_mod_cast h
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 by norm_num)
  rw [← objective_mul, show (fun u v => 2 * charge u v) =
    (fun u v => ∑ i, (coeff i : ℝ) * delta (shore i) u v) from funext fun u => funext (twice u),
    objective_sum, ← hsum, mul_comm, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [objective_mul, objective_delta hz.symm]
  exact mul_le_mul_of_nonneg_left (hz.subtour _ (proper i).1 (proper i).2) (Nat.cast_nonneg _)

theorem edge_charge (e : E) :
    charge (edge e).1 (edge e).2 = 1 + 9 * (price e : ℝ) := by
  rw [charge, if_neg (loopless e), charge_edges]
  push_cast
  ring

#print axioms charge_symm
#print axioms charge_diag
#print axioms charge_pos
#print axioms charge_triangle
#print axioms charge_lower
#print axioms edge_charge

end GateRing
