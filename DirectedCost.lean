import DirectedBalance
import EmptySlots
import SlotBound

/-!
# Integral Cost Bound

The integral spanning cost of the recursive directed network has the required lower bound.
-/

namespace DirectedGap

open Finset

private theorem weight_zero_cost (r : ℕ) (z : Wire r 0 → ℕ) :
    (∑ e, weight r 0 e * z e) =
      ∑ j : Fin (r+1), (z (false,j) + z (true,j)) := by
  simp only [weight, one_mul]
  change (∑ x : Bool × Fin (r+1), z x) = _
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]
  ac_rfl

private theorem weight_succ_cost (r k : ℕ) (z : Wire r (k+1) → ℕ) :
    (∑ e, weight r (k+1) e * z e) =
      r^(k+1) * (∑ j : Fin (r+1), (z (.inl (false,j)) + z (.inl (true,j)))) +
      ∑ i : Fin r, ∑ e : Wire r k, weight r k e * z (.inr (i,e)) := by
  simp only [weight]
  change (∑ x : Bundle r (Wire r k),
    Sum.elim (fun _ => r^(k+1)) (fun e => weight r k e.2) x * z x) = _
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · simp only [Sum.elim_inl]
    rw [Fintype.sum_bool, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    ring
  · simp only [Sum.elim_inr]
    rw [Fintype.sum_prod_type]

private theorem length_cost (r k : ℕ) (z : Arc r k → ℕ) :
    (∑ e, length r k e * z e) =
      r^(k+1) * (∑ j : Fin r, (z (.inl (false,j)) + z (.inl (true,j)))) +
      ∑ i : Fin r, ∑ e : Wire r k, weight r k e * z (.inr (i,e)) := by
  unfold length
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · simp only [Sum.elim_inl]
    rw [Fintype.sum_bool, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    ring
  · simp only [Sum.elim_inr]
    rw [Fintype.sum_prod_type]

private theorem sum_discount_path {r q : ℕ} (A : Fin (r+1) → ℕ) :
    (∑ i : Fin r, if (A i.castSucc : ℤ) - A i.succ = 0 then 0 else q) =
      q * ∑ i : Fin r, if A i.castSucc ≠ A i.succ then 1 else 0 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : A i.castSucc = A i.succ
  · simp [h]
  · have h' : (A i.castSucc : ℤ) - A i.succ ≠ 0 := by
      simp only [sub_ne_zero]
      exact_mod_cast h
    simp [h, h']

private theorem sum_discount_ring {r q : ℕ} [NeZero r] (A : Fin r → ℕ) :
    (∑ i : Fin r, if (A (i-1) : ℤ) - A i = 0 then 0 else q) =
      q * ∑ i : Fin r, if A (i-1) ≠ A i then 1 else 0 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : A (i-1) = A i
  · simp [h]
  · have h' : (A (i-1) : ℤ) - A i ≠ 0 := by
      simp only [sub_ne_zero]
      exact_mod_cast h
    simp [h, h']

/-- A filled block with fixed outer flow has the recursive cost lower bound. -/
theorem filled_cost_lower {r : ℕ} (k : ℕ) (z : Wire r k → ℕ) (D : ℤ)
    (hfill : Filled (wiring r k) z) (hflow : Flow (wiring r k) z D) :
    2*(k+1)*(r-1)*r^k ≤
      (∑ e, weight r k e * z e) + (if D = 0 then 0 else r^(k+1)) := by
  induction k generalizing D with
  | zero =>
      have hD := rows_flow_converse z D hflow
      have hslots := slots (fun j => z (false,j)) (fun j => z (true,j)) D hD
        (fun i j => hfill.rows_empty_slots i j)
      rw [weight_zero_cost]
      simpa using (Nat.le_trans (Nat.le_add_right (2*(r-1)) _) hslots)
  | succ k ih =>
      let A : Fin (r+1) → ℕ := fun j => z (.inl (false,j))
      let B : Fin (r+1) → ℕ := fun j => z (.inl (true,j))
      obtain ⟨hD,hchildFlow⟩ := block_flow_converse (wiring r k) z D hflow
      have hslot := slots A B D hD
        (fun i j => hfill.block_empty_slots i j)
      have hchild (i : Fin r) := ih
        (D := (z (.inl (false,i.castSucc)) : ℤ) - z (.inl (false,i.succ)))
        (z := fun e => z (.inr (i,e))) (hfill.block_child i) (hchildFlow i)
      have hchildren := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hchild i)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Finset.sum_add_distrib] at hchildren
      change
        r * (2 * (k+1) * (r-1) * r^k) ≤
          (∑ i : Fin r, ∑ e : Wire r k, weight r k e * z (.inr (i,e))) +
          ∑ i : Fin r,
            (if (A i.castSucc : ℤ) - A i.succ = 0 then 0 else r^(k+1)) at hchildren
      rw [sum_discount_path A] at hchildren
      have hslot_mul := Nat.mul_le_mul_left (r^(k+1)) hslot
      have hslot_scaled :
          r^(k+1) * (2*(r-1)) +
              r^(k+1) * (∑ i : Fin r, if A i.castSucc ≠ A i.succ then 1 else 0) ≤
            r^(k+1) * (∑ j : Fin (r+1), (A j + B j)) +
              (if D = 0 then 0 else r^(k+2)) := by
        calc
          _ = r^(k+1) *
              (2*(r-1) + ∑ i : Fin r, if A i.castSucc ≠ A i.succ then 1 else 0) := by
                ring
          _ ≤ r^(k+1) *
              ((∑ j : Fin (r+1), (A j + B j)) + (if D = 0 then 0 else r)) :=
                hslot_mul
          _ = _ := by
            by_cases hD0 : D = 0
            · simp [hD0]
            · simp only [hD0, ↓reduceIte, Nat.mul_add]
              rw [pow_succ]
              ring
      rw [weight_succ_cost]
      dsimp only [A, B] at hslot_scaled hchildren ⊢
      have hexp : k + 1 + 1 = k + 2 := by omega
      rw [hexp]
      have hbase :
          r * (2*(k+1)*(r-1)*r^k) + r^(k+1) * (2*(r-1)) =
            2*(k+2)*(r-1)*r^(k+1) := by
        rw [pow_succ]
        ring
      rw [← hbase]
      omega

/-- Each integral spanning solution has the recursive network cost lower bound. -/
theorem spanning_cost_lower {r : ℕ} [NeZero r] (_hr : 6 ≤ r) (k : ℕ)
    (z : Arc r k → ℕ) (hspan : Spanning (network r k) z) :
    2*(k+2)*(r-1)*r^(k+1) ≤ (∑ e, length r k e * z e) + r^(k+2) := by
  let A : Fin r → ℕ := fun j => z (.inl (false,j))
  let B : Fin r → ℕ := fun j => z (.inl (true,j))
  obtain ⟨D,hD,hchildFlow⟩ := ring_flow_converse (wiring r k) z hspan.1
  have hslot := cyclic_slots A B D hD
    (fun i j => hspan.ring_empty_slots i j)
  have hchild (i : Fin r) := filled_cost_lower k (fun e => z (.inr (i,e)))
    ((z (.inl (false,i-1)) : ℤ) - z (.inl (false,i)))
    (hspan.ring_child i) (hchildFlow i)
  have hchildren := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hchild i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_add_distrib] at hchildren
  change
    r * (2*(k+1)*(r-1)*r^k) ≤
      (∑ i : Fin r, ∑ e : Wire r k, weight r k e * z (.inr (i,e))) +
      ∑ i : Fin r, (if (A (i-1) : ℤ) - A i = 0 then 0 else r^(k+1)) at hchildren
  rw [sum_discount_ring A] at hchildren
  have hslot_mul := Nat.mul_le_mul_left (r^(k+1)) hslot
  have hslot_scaled :
      r^(k+1) * (2*(r-1)) +
          r^(k+1) * (∑ i : Fin r, if A (i-1) ≠ A i then 1 else 0) ≤
        r^(k+1) * (∑ j : Fin r, (A j + B j)) + r^(k+2) := by
    calc
      _ = r^(k+1) *
          (2*(r-1) + ∑ i : Fin r, if A (i-1) ≠ A i then 1 else 0) := by ring
      _ ≤ r^(k+1) * ((∑ j : Fin r, (A j + B j)) + r) := hslot_mul
      _ = _ := by
        rw [Nat.mul_add, pow_succ]
        ring
  rw [length_cost]
  dsimp only [A, B] at hslot_scaled hchildren ⊢
  have hbase :
      r * (2*(k+1)*(r-1)*r^k) + r^(k+1) * (2*(r-1)) =
        2*(k+2)*(r-1)*r^(k+1) := by
    rw [pow_succ]
    ring
  rw [← hbase]
  omega

#print axioms filled_cost_lower
#print axioms spanning_cost_lower

end DirectedGap
