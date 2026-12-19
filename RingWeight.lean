import PrismBase
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators

/-!
# Unit bundle weights on the two-ring prism

If each rung has weight `1`, the cut weight of each column is `2`.
With `3` or more columns, the cut weight of each pair of columns is `2` or more.
Thus, the cross weight between two different columns is `1` or less.
If edges only connect adjacent columns, the two adjacent bundles at each column have sum `2`.
Thus, each adjacent bundle has total weight `1`.
-/

namespace PrismBarrier

open Finset FractionalCuts

/-- The two vertices in column `i`. -/
private def col {n : ℕ} (i : Fin n) : Finset (City n) :=
  ({i} : Finset (Fin n)) ×ˢ (univ : Finset Bool)

private lemma mem_col {n : ℕ} {i : Fin n} {v : City n} : v ∈ col i ↔ v.1 = i := by
  simp only [col, mem_product, mem_singleton, mem_univ, and_true]

private lemma card_col {n : ℕ} (i : Fin n) : (col i).card = 2 := by
  simp [col]

private lemma disjoint_col {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Disjoint (col i) (col j) := by
  rw [disjoint_left]
  intro v hi hj
  exact hij ((mem_col.mp hi).symm.trans (mem_col.mp hj))

private lemma crossWeight_col {n : ℕ} (z : City n → City n → ℝ) (i j : Fin n) :
    crossWeight z (col i) (col j) = ∑ a : Bool, ∑ b : Bool, z (i, a) (j, b) := by
  simp [crossWeight, col, sum_product]

private lemma cutWeight_col {n : ℕ} {z : City n → City n → ℝ}
    (hz : SubtourFeasible z) (hr : ∀ i, z (i, false) (i, true) = 1) (i : Fin n) :
    cutWeight z (col i) = 2 := by
  rw [cutWeight_eq_two_mul_card_sub hz.row_sum, card_col, crossWeight_col]
  simp only [Fintype.sum_bool, hz.diag_zero, hz.symm (i, true) (i, false), hr i]
  norm_num

private lemma cutWeight_union_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {z : V → V → ℝ} (hsym : ∀ u v, z u v = z v u) {A B : Finset V} (hd : Disjoint A B) :
    cutWeight z A + cutWeight z B = cutWeight z (A ∪ B) + 2 * crossWeight z A B := by
  have h := posimodularity hsym A Bᶜ
  have h1 : A \ Bᶜ = ∅ := by
    ext v
    simp only [mem_sdiff, mem_compl, not_not, not_mem_empty, iff_false]
    exact fun ⟨ha, hb⟩ => disjoint_left.mp hd ha hb
  have h2 : Bᶜ \ A = (A ∪ B)ᶜ := by
    ext v
    simp [and_comm]
  have h3 : A ∩ Bᶜ = A := by
    ext v
    simp only [mem_inter, mem_compl, and_iff_left_iff_imp]
    exact fun ha hb => disjoint_left.mp hd ha hb
  have h4 : (A ∪ Bᶜ)ᶜ = B := by
    ext v
    simp only [mem_compl, mem_union, not_or, not_not, and_iff_right_iff_imp]
    exact fun hb ha => disjoint_left.mp hd ha hb
  rw [h1, h2, h3, h4, cutWeight_compl hsym B, cutWeight_compl hsym (A ∪ B)] at h
  have h0 : cutWeight z (∅ : Finset V) = 0 := by simp [cutWeight, crossWeight]
  linarith

private lemma crossWeight_union_right {V : Type*} [Fintype V] [DecidableEq V]
    (z : V → V → ℝ) {A B C : Finset V} (hd : Disjoint B C) :
    crossWeight z A (B ∪ C) = crossWeight z A B + crossWeight z A C := by
  unfold crossWeight
  simp_rw [sum_union hd]
  exact sum_add_distrib

private lemma crossWeight_col_le_one {n : ℕ} (hn : 3 ≤ n) {z : City n → City n → ℝ}
    (hz : SubtourFeasible z) (hr : ∀ i, z (i, false) (i, true) = 1)
    {i j : Fin n} (hij : i ≠ j) :
    crossWeight z (col i) (col j) ≤ 1 := by
  have hd : Disjoint (col i) (col j) := disjoint_col hij
  have hne : (col i ∪ col j).Nonempty :=
    ⟨(i, false), mem_union_left _ (mem_col.mpr rfl)⟩
  have hproper : col i ∪ col j ≠ univ := by
    intro huniv
    have hcard : (col i ∪ col j).card = Fintype.card (City n) := by
      rw [huniv, card_univ]
    rw [card_union_of_disjoint hd, card_col, card_col] at hcard
    simp only [City, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hcard
    omega
  have hsub := hz.subtour (col i ∪ col j) hne hproper
  have hu := cutWeight_union_disjoint hz.symm hd
  rw [cutWeight_col hz hr i, cutWeight_col hz hr j] at hu
  linarith

private lemma cutWeight_col_eq_neighbors {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {z : City n → City n → ℝ}
    (hs : ∀ i j a t, i ≠ j → i + 1 ≠ j → j + 1 ≠ i → z (i, a) (j, t) = 0) (i : Fin n) :
    cutWeight z (col i) =
      crossWeight z (col i) (col (i + 1)) + crossWeight z (col i) (col (i - 1)) := by
  have hsub : col (i + 1) ∪ col (i - 1) ⊆ (col i)ᶜ := by
    intro v hv
    rw [mem_compl, mem_col]
    rcases mem_union.mp hv with hv1 | hv2
    · rw [mem_col.mp hv1]
      exact add_one_ne_self hn i
    · rw [mem_col.mp hv2]
      exact sub_one_ne_self hn i
  have hcut : cutWeight z (col i) = crossWeight z (col i) (col (i + 1) ∪ col (i - 1)) := by
    unfold cutWeight crossWeight
    refine sum_congr rfl fun u hu => ?_
    symm
    refine sum_subset hsub fun v hv hvn => ?_
    rcases u with ⟨ui, a⟩
    rcases v with ⟨vj, t⟩
    rw [show ui = i from mem_col.mp hu]
    have hne0 : i ≠ vj := by
      intro h
      exact (mem_compl.mp hv) (mem_col.mpr h.symm)
    have hne1 : i + 1 ≠ vj := by
      intro h
      exact hvn (mem_union_left _ (mem_col.mpr h.symm))
    have hne2 : vj + 1 ≠ i := by
      intro h
      have hvj : vj = i - 1 := eq_sub_of_add_eq h
      exact hvn (mem_union_right _ (mem_col.mpr hvj))
    exact hs i vj a t hne0 hne1 hne2
  rw [hcut, crossWeight_union_right z (disjoint_col (add_one_ne_sub_one hn i))]

/-- Each adjacent bundle between columns `i` and `i + 1` has total weight `1`. -/
theorem bundle_unit {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {z : City n → City n → ℝ}
    (hz : FractionalCuts.SubtourFeasible z)
    (hr : ∀ i, z (i, false) (i, true) = 1)
    (hs : ∀ i j a t, i ≠ j → i + 1 ≠ j → j + 1 ≠ i → z (i, a) (j, t) = 0) :
    ∀ i, ∑ a : Bool, ∑ t : Bool, z (i, a) (i + 1, !t) = 1 := by
  intro i
  have hsum :
      crossWeight z (col i) (col (i + 1)) + crossWeight z (col i) (col (i - 1)) = 2 := by
    rw [← cutWeight_col_eq_neighbors hn hs i, cutWeight_col hz hr i]
  have hle1 : crossWeight z (col i) (col (i + 1)) ≤ 1 :=
    crossWeight_col_le_one hn hz hr (add_one_ne_self hn i).symm
  have hle2 : crossWeight z (col i) (col (i - 1)) ≤ 1 :=
    crossWeight_col_le_one hn hz hr (sub_one_ne_self hn i).symm
  have heq : crossWeight z (col i) (col (i + 1)) = 1 := by linarith
  rw [← heq, crossWeight_col]
  refine sum_congr rfl fun a _ => ?_
  simp [Fintype.sum_bool, add_comm]

#print axioms bundle_unit

end PrismBarrier
