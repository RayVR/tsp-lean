import ChainChoice

namespace RailBridge.Subdivision

open Finset

noncomputable section

theorem chain_average {B : Type} [Fintype B] [DecidableEq B] {n : ℕ}
    (hn : 3 ≤ n) (R : Equiv.Perm (B × Bool))
    (t : (B × Fin n) × Bool → Bool)
    (J : Type) [Fintype J] (w : J → ℝ)
    (D : J → Finset (B ⊕ (B × Bool)))
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (hb : ∀ e, (∑ j, w j * if e ∈ D j then 1 else 0) = 1 / 3)
    (p : (B × Fin n) × Bool) (U A C : ℝ)
    (hr : ∀ j,
      (∑ s : Bool,
        ((if chainRow hn R t (D j) s p then A else 0) +
          2 * (if chainRepair (D j) s p then A else 0))) ≤
        if p.2 && decide (p.1.2.val < 2) then
          (if Sum.inl p.1.1 ∈ D j then 2 * A else A)
        else (if Sum.inl p.1.1 ∈ D j then 0 else 2 * A)) :
    (∑ j, ∑ s : Bool, w j / 2 *
      (U + (if chainDouble hn R t (D j) s p then U else 0) +
        ((if chainRow hn R t (D j) s p then A else 0) +
          (if chainCross hn R t (D j) s p then C else 0) +
          2 * (if chainRepair (D j) s p then A else 0)))) ≤
      4 / 3 * (U + (A + C) / 2) := by
  classical
  have hchoice (e : B ⊕ (B × Bool)) (a b : ℝ) :
      (∑ j, w j / 2 * if e ∈ D j then a else b) = a / 6 + b / 3 := by
    calc
      (∑ j, w j / 2 * if e ∈ D j then a else b) =
          (a - b) / 2 * (∑ j, w j * if e ∈ D j then 1 else 0) +
            b / 2 * ∑ j, w j := by
              rw [mul_sum, mul_sum, ← sum_add_distrib]
              apply sum_congr rfl
              intro j _
              by_cases he : e ∈ D j <;> simp [he] <;> ring
      _ = a / 6 + b / 3 := by rw [hb e, hs]; ring
  have hdouble :
      (∑ j, ∑ s : Bool, w j / 2 *
        (if chainDouble hn R t (D j) s p then U else 0)) = U / 3 := by
    calc
      (∑ j, ∑ s : Bool, w j / 2 *
        (if chainDouble hn R t (D j) s p then U else 0)) =
          ∑ s : Bool, ∑ j, w j / 2 *
            (if chainDouble hn R t (D j) s p then U else 0) := sum_comm
      _ = ∑ _s : Bool, U / 6 := by
        apply sum_congr rfl
        intro s _
        simpa [chainDouble] using hchoice
          (Sum.inr (extraLabel hn R t s p)) U 0
      _ = U / 3 := by rw [Fintype.sum_bool]; ring
  have hcross :
      (∑ j, ∑ s : Bool, w j / 2 *
        (if chainCross hn R t (D j) s p then C else 0)) = 2 * C / 3 := by
    calc
      (∑ j, ∑ s : Bool, w j / 2 *
        (if chainCross hn R t (D j) s p then C else 0)) =
          ∑ s : Bool, ∑ j, w j / 2 *
            (if chainCross hn R t (D j) s p then C else 0) := sum_comm
      _ = ∑ _s : Bool, C / 3 := by
        apply sum_congr rfl
        intro s _
        simpa [chainCross] using hchoice
          (Sum.inr (crossLabel hn R t s p)) 0 C
      _ = 2 * C / 3 := by rw [Fintype.sum_bool]; ring
  have hbase : (∑ j, ∑ _s : Bool, w j / 2 * U) = U := by
    simp only [Fintype.sum_bool]
    calc
      (∑ j, (w j / 2 * U + w j / 2 * U)) = ∑ j, w j * U := by
        apply sum_congr rfl
        intro j _
        ring
      _ = U := by rw [← sum_mul, hs, one_mul]
  have hrow :
      (∑ j, ∑ s : Bool, w j / 2 *
        ((if chainRow hn R t (D j) s p then A else 0) +
          2 * (if chainRepair (D j) s p then A else 0))) ≤ 2 * A / 3 := by
    calc
      (∑ j, ∑ s : Bool, w j / 2 *
        ((if chainRow hn R t (D j) s p then A else 0) +
          2 * (if chainRepair (D j) s p then A else 0))) =
          ∑ j, w j / 2 * (∑ s : Bool,
            ((if chainRow hn R t (D j) s p then A else 0) +
              2 * (if chainRepair (D j) s p then A else 0))) := by
                apply sum_congr rfl
                intro j _
                rw [mul_sum]
      _ ≤ ∑ j, w j / 2 *
          (if p.2 && decide (p.1.2.val < 2) then
            (if Sum.inl p.1.1 ∈ D j then 2 * A else A)
          else (if Sum.inl p.1.1 ∈ D j then 0 else 2 * A)) := by
            apply sum_le_sum
            intro j _
            exact mul_le_mul_of_nonneg_left (hr j) (div_nonneg (hw j) (by norm_num))
      _ = 2 * A / 3 := by
        by_cases hp : p.2 && decide (p.1.2.val < 2)
        · simp only [hp, Bool.true_eq, if_true]
          rw [hchoice (Sum.inl p.1.1) (2 * A) A]
          ring
        · simp only [hp, Bool.false_eq_true, if_false]
          rw [hchoice (Sum.inl p.1.1) 0 (2 * A)]
          ring
  calc
    (∑ j, ∑ s : Bool, w j / 2 *
      (U + (if chainDouble hn R t (D j) s p then U else 0) +
        ((if chainRow hn R t (D j) s p then A else 0) +
          (if chainCross hn R t (D j) s p then C else 0) +
          2 * (if chainRepair (D j) s p then A else 0)))) =
        (∑ j, ∑ s : Bool, w j / 2 * U) +
          (∑ j, ∑ s : Bool, w j / 2 *
            (if chainDouble hn R t (D j) s p then U else 0)) +
          (∑ j, ∑ s : Bool, w j / 2 *
            ((if chainRow hn R t (D j) s p then A else 0) +
              2 * (if chainRepair (D j) s p then A else 0))) +
          (∑ j, ∑ s : Bool, w j / 2 *
            (if chainCross hn R t (D j) s p then C else 0)) := by
              simp only [mul_add, sum_add_distrib]
              ring
    _ ≤ U + U / 3 + 2 * A / 3 + 2 * C / 3 := by
      rw [hbase, hdouble, hcross]
      linarith
    _ = 4 / 3 * (U + (A + C) / 2) := by ring

#print axioms chain_average

end

end RailBridge.Subdivision
