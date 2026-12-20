import CrossMetric
import CutObjectives

/-!
# Metric and lower bound for the cross charge

The cost `charge` adds `1` for two different cities to `100` times `bill`.
Each cut in `bill` has a minimum objective of `2` on each feasible point.
-/

namespace RailJunction

open Finset RailBridge FractionalCuts CutObjectives

private def cut (i : Index) : Finset City :=
  univ.filter fun v => mark i v = true

private theorem jump_eq_delta (i : Index) (u v : City) :
    (jump (mark i u) (mark i v) : ℝ) = delta (cut i) u v := by
  have hmem (x : City) : decide (x ∈ cut i) = mark i x := by
    simp [cut]
  simp only [jump, delta, hmem]
  split_ifs <;> simp_all

private theorem bill_eq_sum_delta (u v : City) :
    (bill u v : ℝ) = ∑ i, (tariff i : ℝ) * delta (cut i) u v := by
  simp only [bill, Nat.cast_sum, Nat.cast_mul, jump_eq_delta]

private theorem cut_proper (i : Index) :
    (cut i).Nonempty ∧ cut i ≠ univ := by
  obtain ⟨u, v, huv⟩ := marked i
  cases hu : mark i u <;> cases hv : mark i v
  · exact absurd (hu.trans hv.symm) huv
  · refine ⟨⟨v, by simp [cut, hv]⟩, fun h => ?_⟩
    have hmem : u ∈ cut i := h ▸ mem_univ u
    simp [cut, hu] at hmem
  · refine ⟨⟨u, by simp [cut, hu]⟩, fun h => ?_⟩
    have hmem : v ∈ cut i := h ▸ mem_univ v
    simp [cut, hv] at hmem
  · exact absurd (hu.trans hv.symm) huv

private theorem objective_distinct {z : City → City → ℝ} (hz : SubtourFeasible z) :
    objective (fun u v => if u = v then (0 : ℝ) else 1) z = 50 := by
  have hterm (u v : City) : (if u = v then (0 : ℝ) else 1) * z u v = z u v := by
    split_ifs with h
    · subst h
      simp [hz.diag_zero]
    · ring
  have hcard : (Fintype.card City : ℝ) = 50 := by
    norm_num [City, V]
  unfold objective
  simp_rw [hterm, hz.row_sum, sum_const, card_univ, nsmul_eq_mul, hcard]
  norm_num

noncomputable def charge (u v : City) : ℝ :=
  (if u = v then 0 else 1) + 100 * (bill u v : ℝ)

theorem charge_symm (u v : City) : charge u v = charge v u := by
  simp only [charge, bill_eq_sum_delta, eq_comm (a := u)]
  congr 2
  exact sum_congr rfl fun i _ => by rw [delta_symm]

theorem charge_diag (u : City) : charge u u = 0 := by
  simp [charge, bill, jump]

theorem charge_pos {u v : City} (hne : u ≠ v) : 0 < charge u v := by
  simp only [charge, if_neg hne]
  have hbill : (0 : ℝ) ≤ (bill u v : ℝ) := Nat.cast_nonneg _
  linarith

theorem charge_triangle (u v w : City) : charge u w ≤ charge u v + charge v w := by
  have hdist : (if u = w then (0 : ℝ) else 1) ≤
      (if u = v then 0 else 1) + (if v = w then 0 else 1) := by
    by_cases huv : u = v <;> by_cases hvw : v = w
    · subst huv hvw
      norm_num
    · subst huv
      simp [hvw]
    · subst hvw
      simp [huv]
    · split_ifs <;> norm_num
  have hbill : (bill u w : ℝ) ≤ (bill u v : ℝ) + (bill v w : ℝ) := by
    simp only [bill_eq_sum_delta, ← sum_add_distrib, ← mul_add]
    exact sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (delta_triangle (cut i) u v w) (Nat.cast_nonneg _)
  unfold charge
  linarith

theorem charge_lower {z : City → City → ℝ} (hz : SubtourFeasible z) :
    17650 ≤ objective charge z := by
  have hbill_obj : (176 : ℝ) ≤ objective (fun u v => (bill u v : ℝ)) z := by
    have hfun : (fun u v => (bill u v : ℝ)) =
        fun u v => ∑ i, (tariff i : ℝ) * delta (cut i) u v := by
      funext u v
      exact bill_eq_sum_delta u v
    rw [hfun, objective_sum]
    have hterm (i : Index) : (tariff i : ℝ) * 2 ≤
        objective (fun u v => (tariff i : ℝ) * delta (cut i) u v) z := by
      rw [objective_mul, objective_delta hz.symm]
      obtain ⟨hne, hnu⟩ := cut_proper i
      exact mul_le_mul_of_nonneg_left (hz.subtour (cut i) hne hnu) (Nat.cast_nonneg _)
    have hsum : (∑ i : Index, (tariff i : ℝ)) = 88 := by
      exact_mod_cast tariff_sum
    calc
      (176 : ℝ) = (∑ i : Index, (tariff i : ℝ)) * 2 := by rw [hsum]; norm_num
      _ = ∑ i : Index, (tariff i : ℝ) * 2 := by rw [sum_mul]
      _ ≤ ∑ i : Index, objective (fun u v => (tariff i : ℝ) * delta (cut i) u v) z :=
        sum_le_sum fun i _ => hterm i
  have hcharge : objective charge z =
      objective (fun u v => if u = v then (0 : ℝ) else 1) z +
        100 * objective (fun u v => (bill u v : ℝ)) z := by
    rw [show charge = fun u v =>
        (if u = v then (0 : ℝ) else 1) + 100 * (bill u v : ℝ) by rfl,
      objective_add, objective_mul]
  rw [hcharge, objective_distinct hz]
  linarith

#print axioms charge_symm
#print axioms charge_diag
#print axioms charge_pos
#print axioms charge_triangle
#print axioms charge_lower

end RailJunction
