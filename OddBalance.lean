import PrismBase
import Mathlib.Data.Fintype.BigOperators

/-!
# Odd prism balance

This file gives the balance theorem for permutations that use only
edges of the prism graph on `City n` when `n` is odd.
-/

open scoped BigOperators

namespace PrismBarrier

/-- Show that a function on an odd ring is zero if adjacent values have zero sum. -/
theorem odd_alternation {n : ℕ} [NeZero n] (hodd : Odd n)
    (d : Fin n → ℤ) (hstep : ∀ i : Fin n, d i + d (i + 1) = 0) (i : Fin n) :
    d i = 0 := by
  have hiter : ∀ k : ℕ, ∀ j : Fin n, d (j + (k : Fin n)) = (-1 : ℤ) ^ k * d j := by
    intro k
    induction k with
    | zero =>
      intro j
      simp
    | succ k ih =>
      intro j
      have hcast : j + ((k + 1 : ℕ) : Fin n) = (j + (k : Fin n)) + 1 := by
        rw [Nat.cast_add, Nat.cast_one, add_assoc]
      rw [hcast]
      have hneg : d ((j + (k : Fin n)) + 1) = -d (j + (k : Fin n)) := by
        linarith [hstep (j + (k : Fin n))]
      rw [hneg, ih j, pow_succ]
      ring
  have hwrap : i + (n : Fin n) = i := by
    have hn0 : (n : Fin n) = 0 := by
      ext
      simp
    rw [hn0, add_zero]
  have hspec := hiter n i
  rw [hwrap, hodd.neg_one_pow] at hspec
  linarith

/-- The symmetric flow of `σ` between `v` and `w`. -/
def permFlow {n : ℕ} [NeZero n] (σ : Equiv.Perm (City n)) (v w : City n) : ℤ :=
  (if σ v = w then 1 else 0) + (if σ w = v then 1 else 0)

theorem permFlow_symm {n : ℕ} [NeZero n] (σ : Equiv.Perm (City n)) (v w : City n) :
    permFlow σ v w = permFlow σ w v := by
  unfold permFlow
  ring

theorem permFlow_nonneg {n : ℕ} [NeZero n] (σ : Equiv.Perm (City n)) (v w : City n) :
    0 ≤ permFlow σ v w := by
  unfold permFlow
  split_ifs <;> omega

theorem permFlow_row_sum {n : ℕ} [NeZero n] (σ : Equiv.Perm (City n)) (v : City n) :
    ∑ w : City n, permFlow σ v w = 2 := by
  unfold permFlow
  rw [Finset.sum_add_distrib]
  have h1 : (∑ w : City n, if σ v = w then (1 : ℤ) else 0) = 1 := by
    simp
  have h2 : (∑ w : City n, if σ w = v then (1 : ℤ) else 0) = 1 := by
    have heq : ∀ w : City n, (σ w = v) ↔ (w = σ.symm v) :=
      fun w => σ.apply_eq_iff_eq_symm_apply
    simp_rw [heq]
    simp
  omega

theorem permFlow_eq_zero_of_not_adj {n : ℕ} [NeZero n] {σ : Equiv.Perm (City n)}
    (hadj : ∀ u, adj u (σ u)) {v w : City n} (h : ¬adj v w) :
    permFlow σ v w = 0 := by
  have h1 : σ v ≠ w := fun heq => h (heq ▸ hadj v)
  have h2 : σ w ≠ v := fun heq => h (adj_symm (heq ▸ hadj w))
  simp [permFlow, h1, h2]

theorem permFlow_vertex_balance {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {σ : Equiv.Perm (City n)} (hadj : ∀ u, adj u (σ u)) (i : Fin n) (b : Bool) :
    permFlow σ (i, b) (i, !b) + permFlow σ (i, b) (i + 1, b) +
      permFlow σ (i, b) (i - 1, b) = 2 := by
  let S : Finset (City n) := {(i, !b), (i + 1, b), (i - 1, b)}
  have hsub : ∑ w ∈ S, permFlow σ (i, b) w = ∑ w : City n, permFlow σ (i, b) w := by
    refine Finset.sum_subset (Finset.subset_univ S) ?_
    intro w _ hw
    refine permFlow_eq_zero_of_not_adj hadj ?_
    intro hadjw
    apply hw
    rcases hadjw with ⟨h1, h2⟩ | ⟨h2, h1 | h1⟩
    · have hb : w.2 = !b := by
        cases b <;> cases hw2 : w.2 <;> simp_all
      have hw_eq : w = (i, !b) := Prod.ext h1.symm hb
      simp [S, hw_eq]
    · have hw_eq : w = (i + 1, b) := Prod.ext h1.symm h2.symm
      simp [S, hw_eq]
    · have h1' : w.1 = i - 1 := eq_sub_of_add_eq h1
      have hw_eq : w = (i - 1, b) := Prod.ext h1' h2.symm
      simp [S, hw_eq]
  rw [permFlow_row_sum σ (i, b)] at hsub
  have hne1 : (i, !b) ∉ ({(i + 1, b), (i - 1, b)} : Finset (City n)) := by
    simp
  have hne2 : (i + 1, b) ∉ ({(i - 1, b)} : Finset (City n)) := by
    simp [add_one_ne_sub_one hn i]
  have heval : ∑ w ∈ S, permFlow σ (i, b) w =
      permFlow σ (i, b) (i, !b) +
        (permFlow σ (i, b) (i + 1, b) + permFlow σ (i, b) (i - 1, b)) := by
    dsimp only [S]
    rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton]
  linarith

/-- The flow of `σ` on the gap from `i` to `i + 1` in row `b`. -/
def gapFlow {n : ℕ} [NeZero n] (σ : Equiv.Perm (City n)) (b : Bool) (i : Fin n) : ℤ :=
  permFlow σ (i, b) (i + 1, b)

/-- The two rows have equal flow on each gap of an odd prism. -/
theorem gapFlow_eq {n : ℕ} [NeZero n] (hn : 3 ≤ n) (hodd : Odd n)
    (σ : Equiv.Perm (City n)) (hadj : ∀ v, adj v (σ v)) (i : Fin n) :
    gapFlow σ true i = gapFlow σ false i := by
  have hstep : ∀ j : Fin n,
      (gapFlow σ true j - gapFlow σ false j) +
        (gapFlow σ true (j + 1) - gapFlow σ false (j + 1)) = 0 := by
    intro j
    have htop := permFlow_vertex_balance hn hadj (j + 1) true
    have hbot := permFlow_vertex_balance hn hadj (j + 1) false
    have hrung : permFlow σ (j + 1, false) (j + 1, true) =
        permFlow σ (j + 1, true) (j + 1, false) :=
      permFlow_symm σ _ _
    have hprev_top : permFlow σ (j + 1, true) (j + 1 - 1, true) = gapFlow σ true j := by
      rw [add_sub_cancel_right, permFlow_symm]
      rfl
    have hprev_bot : permFlow σ (j + 1, false) (j + 1 - 1, false) = gapFlow σ false j := by
      rw [add_sub_cancel_right, permFlow_symm]
      rfl
    change permFlow σ (j + 1, true) (j + 1, false) + gapFlow σ true (j + 1) +
        permFlow σ (j + 1, true) (j + 1 - 1, true) = 2 at htop
    change permFlow σ (j + 1, false) (j + 1, true) + gapFlow σ false (j + 1) +
        permFlow σ (j + 1, false) (j + 1 - 1, false) = 2 at hbot
    rw [hprev_top] at htop
    rw [hrung, hprev_bot] at hbot
    linarith
  have hzero := odd_alternation hodd (fun j => gapFlow σ true j - gapFlow σ false j) hstep i
  linarith

/-- Show that the total gap flow is equal to the number of horizontal edges. -/
theorem sum_gapFlow_eq_horizontal_card {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (σ : Equiv.Perm (City n)) (hadj : ∀ v, adj v (σ v)) :
    ∑ i : Fin n, (gapFlow σ true i + gapFlow σ false i) =
      ((Finset.univ.filter (fun v : City n => v.1 ≠ (σ v).1)).card : ℤ) := by
  have hrow : ∀ b : Bool,
      ∑ i : Fin n, gapFlow σ b i =
        ∑ i : Fin n,
          ((if σ (i, b) = (i + 1, b) then (1 : ℤ) else 0) +
            (if σ (i, b) = (i - 1, b) then 1 else 0)) := by
    intro b
    unfold gapFlow permFlow
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    refine Fintype.sum_equiv (Equiv.addRight (1 : Fin n)) _ _ ?_
    intro i
    simp
  have htotal :
      ∑ i : Fin n, (gapFlow σ true i + gapFlow σ false i) =
        ∑ v : City n,
          ((if σ v = (v.1 + 1, v.2) then (1 : ℤ) else 0) +
            (if σ v = (v.1 - 1, v.2) then 1 else 0)) := by
    rw [Finset.sum_add_distrib, hrow true, hrow false]
    have hbool :
        (∑ i : Fin n,
            ((if σ (i, true) = (i + 1, true) then (1 : ℤ) else 0) +
              (if σ (i, true) = (i - 1, true) then 1 else 0))) +
          (∑ i : Fin n,
            ((if σ (i, false) = (i + 1, false) then (1 : ℤ) else 0) +
              (if σ (i, false) = (i - 1, false) then 1 else 0))) =
        ∑ b : Bool, ∑ i : Fin n,
          ((if σ (i, b) = (i + 1, b) then (1 : ℤ) else 0) +
            (if σ (i, b) = (i - 1, b) then 1 else 0)) := by
      simp [Fintype.sum_bool]
    rw [hbool, Finset.sum_comm]
    exact (Fintype.sum_prod_type
      (fun v : City n =>
        (if σ v = (v.1 + 1, v.2) then (1 : ℤ) else 0) +
          (if σ v = (v.1 - 1, v.2) then 1 else 0))).symm
  rw [htotal]
  have hpoint : ∀ v : City n,
      ((if σ v = (v.1 + 1, v.2) then (1 : ℤ) else 0) +
        (if σ v = (v.1 - 1, v.2) then 1 else 0)) =
      if v.1 ≠ (σ v).1 then 1 else 0 := by
    intro v
    rcases hadj v with ⟨h1, _⟩ | ⟨h2, h1 | h1⟩
    · have hne1 : σ v ≠ (v.1 + 1, v.2) := by
        intro heq
        have hv1 : (σ v).1 = v.1 + 1 := congrArg Prod.fst heq
        exact add_one_ne_self hn v.1 (hv1.symm.trans h1.symm)
      have hne2 : σ v ≠ (v.1 - 1, v.2) := by
        intro heq
        have hv1 : (σ v).1 = v.1 - 1 := congrArg Prod.fst heq
        exact sub_one_ne_self hn v.1 (hv1.symm.trans h1.symm)
      rw [if_neg hne1, if_neg hne2, if_neg (not_not.mpr h1)]
      norm_num
    · have heq1 : σ v = (v.1 + 1, v.2) := Prod.ext h1.symm h2.symm
      have hne2 : σ v ≠ (v.1 - 1, v.2) := by
        intro heq
        have hv1 : v.1 + 1 = v.1 - 1 := h1.trans (congrArg Prod.fst heq)
        exact add_one_ne_sub_one hn v.1 hv1
      have hne : v.1 ≠ (σ v).1 := by
        rw [← h1]
        exact (add_one_ne_self hn v.1).symm
      rw [if_pos heq1, if_neg hne2, if_pos hne]
      norm_num
    · have h1' : (σ v).1 = v.1 - 1 := eq_sub_of_add_eq h1
      have heq2 : σ v = (v.1 - 1, v.2) := Prod.ext h1' h2.symm
      have hne1 : σ v ≠ (v.1 + 1, v.2) := by
        intro heq
        have hv1 : v.1 + 1 = v.1 - 1 := (congrArg Prod.fst heq).symm.trans h1'
        exact add_one_ne_sub_one hn v.1 hv1
      have hne : v.1 ≠ (σ v).1 := by
        rw [h1']
        exact (sub_one_ne_self hn v.1).symm
      rw [if_neg hne1, if_pos heq2, if_pos hne]
      norm_num
  simp_rw [hpoint]
  rw [Finset.sum_boole]

/-- Show the balance theorem for adjacent permutations on an odd prism. -/
theorem odd_balance {n : ℕ} [NeZero n] (hn : 3 ≤ n) (hodd : Odd n)
    (σ : Equiv.Perm (City n)) (hadj : ∀ v, adj v (σ v)) :
    ∃ s : Finset (Fin n),
      (∀ v : City n,
        v.1 = (σ v).1 ∨
          ∃ i ∈ s, (v.1 = i ∧ (σ v).1 = i + 1) ∨ (v.1 = i + 1 ∧ (σ v).1 = i)) ∧
      2 * s.card ≤ (Finset.univ.filter (fun v : City n => v.1 ≠ (σ v).1)).card := by
  let s : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => 0 < gapFlow σ true i)
  refine ⟨s, ?_, ?_⟩
  · intro v
    rcases hadj v with ⟨h1, _⟩ | ⟨h2, h1 | h1⟩
    · exact Or.inl h1
    · refine Or.inr ⟨v.1, ?_, Or.inl ⟨rfl, h1.symm⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hpos : 0 < gapFlow σ v.2 v.1 := by
        have hv : σ (v.1, v.2) = (v.1 + 1, v.2) := by
          have : (v.1, v.2) = v := rfl
          rw [this]
          exact Prod.ext h1.symm h2.symm
        unfold gapFlow permFlow
        rw [if_pos hv]
        split_ifs <;> omega
      cases hb : v.2
      · rw [hb] at hpos
        rw [gapFlow_eq hn hodd σ hadj v.1]
        exact hpos
      · rw [hb] at hpos
        exact hpos
    · refine Or.inr ⟨(σ v).1, ?_, Or.inr ⟨h1.symm, rfl⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hpos : 0 < gapFlow σ v.2 (σ v).1 := by
        have hv : σ ((σ v).1 + 1, v.2) = ((σ v).1, v.2) := by
          have hv_eq : ((σ v).1 + 1, v.2) = v := Prod.ext h1 rfl
          rw [hv_eq]
          exact Prod.ext rfl h2.symm
        unfold gapFlow permFlow
        rw [if_pos hv]
        split_ifs <;> omega
      cases hb : v.2
      · rw [hb] at hpos
        rw [gapFlow_eq hn hodd σ hadj (σ v).1]
        exact hpos
      · rw [hb] at hpos
        exact hpos
  · have hle : (2 * s.card : ℤ) ≤
        ((Finset.univ.filter (fun v : City n => v.1 ≠ (σ v).1)).card : ℤ) := by
      rw [← sum_gapFlow_eq_horizontal_card hn σ hadj]
      calc
        (2 * s.card : ℤ) = ∑ _i ∈ s, (2 : ℤ) := by simp [mul_comm]
        _ ≤ ∑ i ∈ s, (gapFlow σ true i + gapFlow σ false i) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hpos : 0 < gapFlow σ true i := (Finset.mem_filter.mp hi).2
          have heq : gapFlow σ true i = gapFlow σ false i := gapFlow_eq hn hodd σ hadj i
          omega
        _ ≤ ∑ i ∈ Finset.univ, (gapFlow σ true i + gapFlow σ false i) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ => ?_
          exact add_nonneg (permFlow_nonneg σ _ _) (permFlow_nonneg σ _ _)
    exact_mod_cast hle

#print axioms odd_alternation
#print axioms gapFlow_eq
#print axioms sum_gapFlow_eq_horizontal_card
#print axioms odd_balance

end PrismBarrier
