import CircleAbsence

/-!
# Cycle cut budget

Weights `p` on vertex sets `U` and edge sets `T` give edge weights `b` from edge weights `a`.
Each proper nonempty cut has `a` weight `≥ 1`.
If each `T s` has a maximum of two cut edges, the cut sum of `b` obeys the condition of `circle_absence`.
Then `circle_absence` gives a maximum limit on the total weight of sets `U s` disjoint from `A`.
-/

namespace RailBridge

open Finset

/-- If `U` is disjoint from `A`, the two vertices of an edge in `T` are on the same side of `A`. -/
lemma disjoint_edge_same_side {V E : Type} [DecidableEq V]
    (g : E → V × V) (U : Finset V) (T : Finset E)
    (hT : ∀ i ∈ T, (g i).1 ∈ U ∧ (g i).2 ∈ U)
    (A : Finset V) (hdisj : Disjoint A U) {i : E} (hi : i ∈ T) :
    (g i).1 ∈ A ↔ (g i).2 ∈ A := by
  obtain ⟨h1, h2⟩ := hT i hi
  exact iff_of_false (disjoint_right.mp hdisj h1) (disjoint_right.mp hdisj h2)

/-- The cut sum of `b` is equal to `(4/3)` of the `a` cut sum minus `(1/2)` of the `T` cut sum. -/
lemma cut_budget_split {R V E : Type} [Fintype R] [Fintype E] [DecidableEq E] [DecidableEq V]
    (g : E → V × V) (T : R → Finset E) (p : R → ℝ) (a b : E → ℝ)
    (hb : ∀ i, b i = (4/3) * a i - (∑ s, if i ∈ T s then p s else 0) / 2)
    (A : Finset V) :
    (∑ i, if (g i).1 ∈ A ↔ (g i).2 ∈ A then 0 else b i) =
      (4/3) * (∑ i, if (g i).1 ∈ A ↔ (g i).2 ∈ A then 0 else a i) -
        (∑ i, if (g i).1 ∈ A ↔ (g i).2 ∈ A then 0 else ∑ s, if i ∈ T s then p s else 0) / 2 := by
  have hterm :
      (∑ i, if (g i).1 ∈ A ↔ (g i).2 ∈ A then 0 else b i) =
        (∑ i, if (g i).1 ∈ A ↔ (g i).2 ∈ A then 0 else (4/3) * a i) -
          (∑ i, if (g i).1 ∈ A ↔ (g i).2 ∈ A then 0 else
            (∑ s, if i ∈ T s then p s else 0) / 2) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    split_ifs
    · ring
    · exact hb i
  rw [hterm, mul_sum, sum_div]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  · refine sum_congr rfl fun i _ => ?_
    split_ifs <;> ring

/-- The contribution is zero if `U` misses `A`. Otherwise, it is at most `2 * w`. -/
lemma single_cut_use_bound {V E : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    (g : E → V × V) (U : Finset V) (T : Finset E)
    (w : ℝ) (hw : 0 ≤ w)
    (hT : ∀ i ∈ T, (g i).1 ∈ U ∧ (g i).2 ∈ U)
    (A : Finset V)
    (hcard : (T.filter fun i => ¬ ((g i).1 ∈ A ↔ (g i).2 ∈ A)).card ≤ 2) :
    (∑ i, if (g i).1 ∈ A ↔ (g i).2 ∈ A then 0 else if i ∈ T then w else 0) ≤
      2 * (if Disjoint A U then 0 else w) := by
  by_cases hdisj : Disjoint A U
  · rw [if_pos hdisj, mul_zero]
    have hzero :
        (∑ i, if (g i).1 ∈ A ↔ (g i).2 ∈ A then 0 else if i ∈ T then w else 0) = 0 := by
      refine sum_eq_zero fun i _ => ?_
      split_ifs with hsame hi
      · rfl
      · exact absurd (disjoint_edge_same_side g U T hT A hdisj hi) hsame
      · rfl
    linarith
  · rw [if_neg hdisj]
    have hsum :
        (∑ i, if (g i).1 ∈ A ↔ (g i).2 ∈ A then 0 else if i ∈ T then w else 0) =
          ((T.filter fun i => ¬ ((g i).1 ∈ A ↔ (g i).2 ∈ A)).card : ℝ) * w := by
      calc
        (∑ i, if (g i).1 ∈ A ↔ (g i).2 ∈ A then 0 else if i ∈ T then w else 0)
          = ∑ i : E, if i ∈ T.filter (fun i => ¬ ((g i).1 ∈ A ↔ (g i).2 ∈ A)) then w else 0 := by
              refine sum_congr rfl fun i _ => ?_
              simp only [mem_filter]
              by_cases hsame : (g i).1 ∈ A ↔ (g i).2 ∈ A
              · simp [hsame]
              · by_cases hi : i ∈ T <;> simp [hsame, hi]
        _ = ∑ _i ∈ T.filter (fun i => ¬ ((g i).1 ∈ A ↔ (g i).2 ∈ A)), w := by
              rw [sum_ite_mem, univ_inter]
        _ = ((T.filter fun i => ¬ ((g i).1 ∈ A ↔ (g i).2 ∈ A)).card : ℝ) * w := by
              rw [sum_const, nsmul_eq_mul]
    rw [hsum]
    have hcardR : ((T.filter fun i => ¬ ((g i).1 ∈ A ↔ (g i).2 ∈ A)).card : ℝ) ≤ 2 := by
      exact_mod_cast hcard
    exact mul_le_mul_of_nonneg_right hcardR hw

/-- The cut sum from `T` is equal to or less than `2` multiplied by the weight of sets `U s` not disjoint from `A`. -/
lemma expected_cut_use_bound {R V E : Type} [Fintype R] [Fintype E] [DecidableEq E] [DecidableEq V]
    (g : E → V × V) (U : R → Finset V) (T : R → Finset E)
    (p : R → ℝ) (hp : ∀ s, 0 ≤ p s)
    (hT : ∀ s, ∀ i ∈ T s, (g i).1 ∈ U s ∧ (g i).2 ∈ U s)
    (A : Finset V)
    (hcard : ∀ s, ((T s).filter fun i => ¬ ((g i).1 ∈ A ↔ (g i).2 ∈ A)).card ≤ 2) :
    (∑ i, if (g i).1 ∈ A ↔ (g i).2 ∈ A then 0 else ∑ s, if i ∈ T s then p s else 0) ≤
      2 * ∑ s, if Disjoint A (U s) then 0 else p s := by
  calc
    (∑ i, if (g i).1 ∈ A ↔ (g i).2 ∈ A then 0 else ∑ s, if i ∈ T s then p s else 0)
      = ∑ i, ∑ s, if (g i).1 ∈ A ↔ (g i).2 ∈ A then 0 else if i ∈ T s then p s else 0 := by
          refine sum_congr rfl fun i _ => ?_
          split_ifs
          · simp
          · rfl
    _ = ∑ s, ∑ i, if (g i).1 ∈ A ↔ (g i).2 ∈ A then 0 else if i ∈ T s then p s else 0 :=
          sum_comm
    _ ≤ ∑ s, 2 * (if Disjoint A (U s) then 0 else p s) :=
          sum_le_sum fun s _ =>
            single_cut_use_bound g (U s) (T s) (p s) (hp s) (hT s) A (hcard s)
    _ = 2 * ∑ s, if Disjoint A (U s) then 0 else p s := by
          rw [mul_sum]

/-- The weight of sets `U s` disjoint from `A` is equal to or less than the `b` cut sum divided by `2` plus `∑ i ∈ A, d i`. -/
theorem missed_cut_bound {R V E : Type} [Fintype R] [Fintype E] [DecidableEq E] [DecidableEq V]
    (g : E → V × V) (U : R → Finset V) (T : R → Finset E)
    (p : R → ℝ) (hp : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1)
    (d : V → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hdef : ∀ i, d i = 1/3 - (∑ s, if i ∈ U s then p s else 0) / 2)
    (hT : ∀ s, ∀ i ∈ T s, (g i).1 ∈ U s ∧ (g i).2 ∈ U s)
    (a b : E → ℝ)
    (hb : ∀ i, b i = (4/3) * a i - (∑ s, if i ∈ T s then p s else 0) / 2)
    (A : Finset V) (hne : A.Nonempty)
    (hcut : 1 ≤ ∑ i, if (g i).1 ∈ A ↔ (g i).2 ∈ A then 0 else a i)
    (hs : (2 ≤ A.card ∧ 2/3 ≤ ∑ i, if (g i).1 ∈ A ↔ (g i).2 ∈ A then 0 else b i) ∨
      ∀ s, ((T s).filter fun i => ¬ ((g i).1 ∈ A ↔ (g i).2 ∈ A)).card ≤ 2) :
    (∑ s, if Disjoint A (U s) then p s else 0) ≤
      (∑ i, if (g i).1 ∈ A ↔ (g i).2 ∈ A then 0 else b i) / 2 + ∑ i ∈ A, d i := by
  refine circle_absence U p hp hp1 d hd hdef A hne
    (∑ i, if (g i).1 ∈ A ↔ (g i).2 ∈ A then 0 else b i) ?_
  rcases hs with h1 | hcard
  · exact Or.inl h1
  · right
    have hsplit := cut_budget_split g T p a b hb A
    have huse := expected_cut_use_bound g U T p hp hT A hcard
    linarith

#print axioms missed_cut_bound

end RailBridge
