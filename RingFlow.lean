import PrismBase
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Defs

/-!
# Shortest path in an open ring flow

A unit flow on a ring opens at column `b`.
A minimum cost path uses only steps of positive weight.
The cost of this path is less than or equal to the weighted cost of the flow.
-/

namespace PrismBarrier

open scoped BigOperators Classical

section LayeredFlow

variable {α : Type*} [Fintype α]

/-- The states `t` with positive transition weight from `a`. -/
private noncomputable def posOut (w : α → α → ℝ) (a : α) : Finset α :=
  Finset.univ.filter fun t => 0 < w a t

/-- The minimum path cost from state `a` to the last layer. -/
private noncomputable def layerDP :
    ∀ {m : ℕ}, (Fin m → α → α → ℝ) → (Fin m → α → α → ℝ) → α → ℝ
  | 0, _, _, _ => 0
  | _ + 1, w, d, a =>
      if h : (posOut (w 0) a).Nonempty then
        (posOut (w 0) a).inf' h fun t =>
          d 0 a t + layerDP (fun k => w k.succ) (fun k => d k.succ) t
      else 0

private theorem layerDP_mul_le_step {m : ℕ} (w d : Fin (m + 1) → α → α → ℝ)
    (hw : ∀ a t, 0 ≤ w 0 a t) (a t : α) :
    w 0 a t * layerDP w d a ≤
      w 0 a t * (d 0 a t + layerDP (fun k => w k.succ) (fun k => d k.succ) t) := by
  rcases eq_or_lt_of_le (hw a t) with h0 | hpos
  · rw [← h0, zero_mul, zero_mul]
  · have ht : t ∈ posOut (w 0) a := by simp [posOut, hpos]
    have hne : (posOut (w 0) a).Nonempty := ⟨t, ht⟩
    have hle : layerDP w d a ≤
        d 0 a t + layerDP (fun k => w k.succ) (fun k => d k.succ) t := by
      simp only [layerDP, dif_pos hne]
      exact Finset.inf'_le _ ht
    exact mul_le_mul_of_nonneg_left hle (le_of_lt hpos)

private theorem layerDP_weighted_le :
    ∀ {m : ℕ} (w d : Fin (m + 1) → α → α → ℝ),
      (∀ k a t, 0 ≤ w k a t) →
      (∀ i j : Fin (m + 1), i.val + 1 = j.val → ∀ t, (∑ a, w i a t) = ∑ a, w j t a) →
      ∑ a, (∑ t, w 0 a t) * layerDP w d a ≤
        ∑ k : Fin (m + 1), ∑ a, ∑ t, w k a t * d k a t
  | 0, w, d, hw, _ => by
      calc
        ∑ a, (∑ t, w 0 a t) * layerDP w d a
            = ∑ a, ∑ t, w 0 a t * layerDP w d a := by simp_rw [Finset.sum_mul]
        _ ≤ ∑ a, ∑ t, w 0 a t * d 0 a t :=
              Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun t _ => by
                simpa [layerDP] using layerDP_mul_le_step w d (hw 0) a t
        _ = ∑ k : Fin 1, ∑ a, ∑ t, w k a t * d k a t := by
              rw [Fin.sum_univ_one]
  | m + 1, w, d, hw, hflow => by
      let w' : Fin (m + 1) → α → α → ℝ := fun k => w k.succ
      let d' : Fin (m + 1) → α → α → ℝ := fun k => d k.succ
      have hflow' : ∀ i j : Fin (m + 1), i.val + 1 = j.val →
          ∀ t, (∑ a, w' i a t) = ∑ a, w' j t a :=
        fun i j hij t => hflow i.succ j.succ (by simp [hij]) t
      have hih := layerDP_weighted_le w' d' (fun k => hw k.succ) hflow'
      have h01 : ∀ t, (∑ a, w 0 a t) = ∑ a, w' 0 t a :=
        hflow 0 (0 : Fin (m + 1)).succ rfl
      calc
        ∑ a, (∑ t, w 0 a t) * layerDP w d a
            = ∑ a, ∑ t, w 0 a t * layerDP w d a := by simp_rw [Finset.sum_mul]
        _ ≤ ∑ a, ∑ t, w 0 a t * (d 0 a t + layerDP w' d' t) :=
              Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun t _ =>
                layerDP_mul_le_step w d (hw 0) a t
        _ = (∑ a, ∑ t, w 0 a t * d 0 a t) + ∑ a, ∑ t, w 0 a t * layerDP w' d' t := by
              simp_rw [mul_add, Finset.sum_add_distrib]
        _ = (∑ a, ∑ t, w 0 a t * d 0 a t) + ∑ t, (∑ a, w' 0 t a) * layerDP w' d' t := by
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [← Finset.sum_mul, h01 t]
        _ ≤ (∑ a, ∑ t, w 0 a t * d 0 a t) +
              ∑ k : Fin (m + 1), ∑ a, ∑ t, w' k a t * d' k a t :=
              add_le_add_left hih _
        _ = ∑ k : Fin (m + 2), ∑ a, ∑ t, w k a t * d k a t :=
              (Fin.sum_univ_succ fun k => ∑ a, ∑ t, w k a t * d k a t).symm

private theorem exists_path_eq_layerDP :
    ∀ {m : ℕ} (w d : Fin m → α → α → ℝ),
      (∀ k a t, 0 ≤ w k a t) →
      (∀ i j : Fin m, i.val + 1 = j.val → ∀ t, (∑ a, w i a t) = ∑ a, w j t a) →
      ∀ a : α, (∀ h : 0 < m, 0 < ∑ t, w ⟨0, h⟩ a t) →
      ∃ u v : Fin m → α,
        (∀ h : 0 < m, u ⟨0, h⟩ = a) ∧
        (∀ i j : Fin m, i.val + 1 = j.val → v i = u j) ∧
        (∀ k : Fin m, 0 < w k (u k) (v k)) ∧
        (∑ k : Fin m, d k (u k) (v k)) = layerDP w d a
  | 0, _, _, _, _, _, _ =>
      ⟨Fin.elim0, Fin.elim0, fun h => (Nat.not_lt_zero 0 h).elim,
        fun i => i.elim0, fun k => k.elim0, by simp [layerDP]⟩
  | m + 1, w, d, hw, hflow, a, ha => by
      let w' : Fin m → α → α → ℝ := fun k => w k.succ
      let d' : Fin m → α → α → ℝ := fun k => d k.succ
      have ha0 : 0 < ∑ t, w 0 a t := ha (Nat.succ_pos m)
      have hne : (posOut (w 0) a).Nonempty := by
        obtain ⟨t, _, ht⟩ := Finset.exists_lt_of_sum_lt (f := fun _ => (0 : ℝ)) (by simpa using ha0)
        exact ⟨t, by simp [posOut, ht]⟩
      obtain ⟨t, ht, hdp⟩ :=
        Finset.exists_mem_eq_inf' hne fun t => d 0 a t + layerDP w' d' t
      have htpos : 0 < w 0 a t := by simpa [posOut] using ht
      have hflow' : ∀ i j : Fin m, i.val + 1 = j.val →
          ∀ s, (∑ x, w' i x s) = ∑ x, w' j s x :=
        fun i j hij s => hflow i.succ j.succ (by simp [hij]) s
      have htsum : ∀ h : 0 < m, 0 < ∑ x, w' ⟨0, h⟩ t x := by
        intro h
        have hbal : (∑ x, w 0 x t) = ∑ x, w' ⟨0, h⟩ t x :=
          hflow 0 (⟨0, h⟩ : Fin m).succ rfl t
        rw [← hbal]
        exact lt_of_lt_of_le htpos
          (Finset.single_le_sum (fun x _ => hw 0 x t) (Finset.mem_univ a))
      obtain ⟨u', v', hu0', hmatch', hsupp', hcost'⟩ :=
        exists_path_eq_layerDP w' d' (fun k => hw k.succ) hflow' t htsum
      refine ⟨Fin.cons a u', Fin.cons t v', fun _ => rfl, ?_, ?_, ?_⟩
      · intro i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · intro hij; simp at hij
        · intro hij
          simp only [Fin.val_zero, Fin.val_succ, zero_add] at hij
          have hpos : 0 < m := by omega
          have hj0 : j' = ⟨0, hpos⟩ := Fin.ext (show j'.val = 0 by omega)
          subst hj0
          simpa using (hu0' hpos).symm
        · intro hij; simp at hij
        · intro hij
          simp only [Fin.val_succ, Nat.add_right_cancel_iff] at hij
          simpa using hmatch' i' j' hij
      · intro k
        refine Fin.cases ?_ (fun k' => ?_) k
        · simpa using htpos
        · simpa using hsupp' k'
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [hcost', layerDP, dif_pos hne]
        exact hdp.symm

private theorem chain_flow {m : ℕ} (w d : Fin (m + 1) → α → α → ℝ)
    (hw : ∀ k a t, 0 ≤ w k a t)
    (hunit : ∑ a, ∑ t, w 0 a t = 1)
    (hflow : ∀ i j : Fin (m + 1), i.val + 1 = j.val → ∀ t, (∑ a, w i a t) = ∑ a, w j t a) :
    ∃ u v : Fin (m + 1) → α,
      (∀ i j : Fin (m + 1), i.val + 1 = j.val → v i = u j) ∧
      (∀ k : Fin (m + 1), 0 < w k (u k) (v k)) ∧
      (∑ k : Fin (m + 1), d k (u k) (v k)) ≤
        ∑ k : Fin (m + 1), ∑ a, ∑ t, w k a t * d k a t := by
  let S0 : Finset α := Finset.univ.filter fun a => 0 < ∑ t, w 0 a t
  have hS0 : S0.Nonempty := by
    have hpos : ∑ _a : α, (0 : ℝ) < ∑ a, ∑ t, w 0 a t := by simp [hunit]
    obtain ⟨a, _, ha⟩ := Finset.exists_lt_of_sum_lt hpos
    exact ⟨a, by simp [S0, ha]⟩
  obtain ⟨a0, ha0, hmin⟩ := Finset.exists_mem_eq_inf' hS0 (layerDP w d)
  have ha0pos : 0 < ∑ t, w 0 a0 t := by simpa [S0] using ha0
  obtain ⟨u, v, _, hmatch, hsupp, hcost⟩ :=
    exists_path_eq_layerDP w d hw hflow a0 (fun _ => ha0pos)
  refine ⟨u, v, hmatch, hsupp, ?_⟩
  have hmin_le : layerDP w d a0 ≤ ∑ a, (∑ t, w 0 a t) * layerDP w d a := by
    calc
      layerDP w d a0 = 1 * layerDP w d a0 := (one_mul _).symm
      _ = (∑ a, ∑ t, w 0 a t) * layerDP w d a0 := by rw [hunit]
      _ = ∑ a, (∑ t, w 0 a t) * layerDP w d a0 := Finset.sum_mul _ _ _
      _ ≤ ∑ a, (∑ t, w 0 a t) * layerDP w d a := by
            refine Finset.sum_le_sum fun a _ => ?_
            have hrow : 0 ≤ ∑ t, w 0 a t := Finset.sum_nonneg fun t _ => hw 0 a t
            rcases eq_or_lt_of_le hrow with h0 | hpos
            · rw [← h0, zero_mul, zero_mul]
            · have ha : a ∈ S0 := by simp [S0, hpos]
              have hle : layerDP w d a0 ≤ layerDP w d a := by
                rw [← hmin]
                exact Finset.inf'_le _ ha
              exact mul_le_mul_of_nonneg_left hle (le_of_lt hpos)
  exact hcost.le.trans (hmin_le.trans (layerDP_weighted_le w d hw hflow))

/-- Find a path of positive weight in an open ring flow on a finite type. -/
theorem ring_flow_support {n : ℕ} [NeZero n] {α : Type*} [Fintype α]
    (b : Fin n) (w d : Fin n → α → α → ℝ)
    (hw : ∀ i a t, 0 ≤ w i a t)
    (hunit : ∑ a, ∑ t, w b a t = 1)
    (hflow : ∀ i t, i + 1 ≠ b → (∑ a, w i a t) = ∑ a, w (i + 1) t a) :
    ∃ u v : Fin n → α,
      (∀ i : Fin n, i + 1 ≠ b → v i = u (i + 1)) ∧
      (∀ i : Fin n, 0 < w i (u i) (v i)) ∧
      (∑ i, d i (u i) (v i)) ≤ (∑ i, ∑ a, ∑ t, w i a t * d i a t) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
      let w' : Fin (m + 1) → α → α → ℝ := fun k => w (k + b)
      let d' : Fin (m + 1) → α → α → ℝ := fun k => d (k + b)
      have hunit' : ∑ a, ∑ t, w' 0 a t = 1 := by
        simpa [w'] using hunit
      have hflow' : ∀ i j : Fin (m + 1), i.val + 1 = j.val →
          ∀ t, (∑ a, w' i a t) = ∑ a, w' j t a := by
        intro i j hij t
        have hstep : i + 1 = j := by
          apply Fin.ext
          rw [Fin.val_add_one, if_neg (fun h => by simp [h] at hij; omega), hij]
        have hadd : (i + b) + 1 = j + b := by rw [add_right_comm, hstep]
        have hne : (i + b) + 1 ≠ b := by
          rw [hadd]
          intro hEq
          have hj0 : j = 0 := by simpa using hEq
          simp [hj0] at hij
        simpa [w', hadd] using hflow (i + b) t hne
      obtain ⟨u', v', hmatch', hsupp', hcost'⟩ :=
        chain_flow w' d' (fun k => hw (k + b)) hunit' hflow'
      refine ⟨fun i => u' (i - b), fun i => v' (i - b), ?_, ?_, ?_⟩
      · intro i hne
        apply hmatch' (i - b) ((i + 1) - b)
        have hsub : (i + 1) - b = (i - b) + 1 := add_sub_right_comm i 1 b
        have hne0 : (i - b) + 1 ≠ 0 := by
          rw [← hsub]
          exact sub_ne_zero.mpr hne
        rw [hsub, Fin.val_add_one, if_neg]
        intro hlast
        apply hne0
        apply Fin.ext
        rw [Fin.val_add_one, if_pos hlast, Fin.val_zero]
      · intro i
        simpa only [w', sub_add_cancel] using hsupp' (i - b)
      · have hL : (∑ i : Fin (m + 1), d i (u' (i - b)) (v' (i - b))) =
            ∑ k : Fin (m + 1), d' k (u' k) (v' k) :=
          (Fintype.sum_equiv (Equiv.addRight b) _ _ fun k => by simp [d']).symm
        have hR : (∑ i : Fin (m + 1), ∑ a, ∑ t, w i a t * d i a t) =
            ∑ k : Fin (m + 1), ∑ a, ∑ t, w' k a t * d' k a t :=
          (Equiv.sum_comp (Equiv.addRight b) fun i => ∑ a, ∑ t, w i a t * d i a t).symm
        rw [hL, hR]
        exact hcost'

end LayeredFlow

#print axioms ring_flow_support

end PrismBarrier
