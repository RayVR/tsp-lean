import PrismBase
import PooledRounding

/-!
# Prism traversal permutations and partition limits

Each index `p : Fin n` gives a single-cycle permutation on `City n`.
On row `false`, the permutation moves `(i, false)` to `(i + 1, false)` for `i ≠ p`
and to `(p, true)` at `i = p`.
On row `true`, the permutation moves `(i, true)` to `(i - 1, true)` for `i ≠ p + 1`
and to `(p + 1, false)` at `i = p + 1`.

With equal weights `1 / n`, each horizontal edge has `n - 1` traversals,
each rung has `2` traversals, and non-edges have `0` traversals.
Each permutation has one orbit, so each invariant map on `City n` is constant.
Together with the marginal limit `α * x n a`, this gives `RailBridge.PartitionBounds`
and a metric tour of cost `α * FractionalCuts.objective c (x n a)` or less.
-/

namespace PrismBarrier

open Finset
open scoped BigOperators

noncomputable section

/-- Equal weight `1 / n` on `Fin n`. -/
def uniformWeight (n : ℕ) : Fin n → ℝ :=
  fun _ => 1 / (n : ℝ)

/-- Each weight `uniformWeight n p` is `0` or more. -/
theorem uniformWeight_nonneg (n : ℕ) (p : Fin n) : 0 ≤ uniformWeight n p := by
  unfold uniformWeight
  positivity

/-- The weights `uniformWeight n` on `Fin n` have sum `1`. -/
theorem sum_uniformWeight {n : ℕ} [NeZero n] :
    ∑ p : Fin n, uniformWeight n p = 1 := by
  unfold uniformWeight
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp [hn]

/-- Traverse permutation with gap `p` on `City n`. -/
def traversePerm {n : ℕ} [NeZero n] (p : Fin n) : Equiv.Perm (City n) where
  toFun := fun
    | (i, false) => if i = p then (p, true) else (i + 1, false)
    | (i, true) => if i = p + 1 then (p + 1, false) else (i - 1, true)
  invFun := fun
    | (j, false) => if j = p + 1 then (p + 1, true) else (j - 1, false)
    | (j, true) => if j = p then (p, false) else (j + 1, true)
  left_inv := by
    rintro ⟨i, b⟩
    cases b
    · by_cases h : i = p
      · subst h
        simp
      · have h1 : i + 1 ≠ p + 1 := fun heq => h (add_right_cancel heq)
        simp [h, h1]
    · by_cases h : i = p + 1
      · subst h
        simp
      · have h1 : i - 1 ≠ p := fun heq => h (eq_add_of_sub_eq heq)
        simp [h, h1]
  right_inv := by
    rintro ⟨j, b⟩
    cases b
    · by_cases h : j = p + 1
      · subst h
        simp
      · have h1 : j - 1 ≠ p := fun heq => h (eq_add_of_sub_eq heq)
        simp [h, h1]
    · by_cases h : j = p
      · subst h
        simp
      · have h1 : j + 1 ≠ p + 1 := fun heq => h (add_right_cancel heq)
        simp [h, h1]

@[simp]
theorem traversePerm_false {n : ℕ} [NeZero n] (p i : Fin n) :
    traversePerm p (i, false) = if i = p then (p, true) else (i + 1, false) := rfl

@[simp]
theorem traversePerm_true {n : ℕ} [NeZero n] (p i : Fin n) :
    traversePerm p (i, true) = if i = p + 1 then (p + 1, false) else (i - 1, true) := rfl

private theorem natCast_fin_ne_zero {n : ℕ} [NeZero n] {k : ℕ} (h0 : 0 < k) (hk : k < n) :
    (k : Fin n) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  rw [Fin.val_natCast, Fin.val_zero, Nat.mod_eq_of_lt hk] at hv
  omega

/-- Each map on `City n` that is constant along `traversePerm p` is constant. -/
theorem traversePerm_const_of_invariant {n : ℕ} [NeZero n] {β : Type*}
    (p : Fin n) (f : City n → β)
    (hf : ∀ v : City n, f v = f (traversePerm p v)) (v w : City n) :
    f v = f w := by
  have hfalse_step : ∀ k : ℕ, k < n → f (p + 1 + (k : Fin n), false) = f (p + 1, false) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      have hne : p + 1 + (k : Fin n) ≠ p := by
        intro heq
        have hcast : p + ((k + 1 : ℕ) : Fin n) = p + 0 := by
          calc
            p + ((k + 1 : ℕ) : Fin n) = p + 1 + (k : Fin n) := by
              rw [Nat.cast_add, Nat.cast_one, add_comm (k : Fin n) 1, add_assoc]
            _ = p := heq
            _ = p + 0 := (add_zero p).symm
        exact natCast_fin_ne_zero (Nat.succ_pos k) hk (add_left_cancel hcast)
      have hstep := hf (p + 1 + (k : Fin n), false)
      rw [traversePerm_false, if_neg hne] at hstep
      have hidx : p + 1 + (k : Fin n) + 1 = p + 1 + ((k + 1 : ℕ) : Fin n) := by
        rw [Nat.cast_add, Nat.cast_one, add_assoc]
      rw [hidx] at hstep
      exact hstep.symm.trans (ih (Nat.lt_of_succ_lt hk))
  have hfalse : ∀ i : Fin n, f (i, false) = f (p + 1, false) := by
    intro i
    have hk : ((i - (p + 1)).val : Fin n) = i - (p + 1) := by
      ext
      simp
    have hi : p + 1 + ((i - (p + 1)).val : Fin n) = i := by
      rw [hk, add_sub_cancel]
    simpa [hi] using hfalse_step (i - (p + 1)).val (i - (p + 1)).isLt
  have hbridge : f (p, true) = f (p + 1, false) := by
    have hp := hf (p, false)
    rw [traversePerm_false, if_pos rfl] at hp
    exact hp.symm.trans (hfalse p)
  have htrue_step : ∀ k : ℕ, k < n → f (p - (k : Fin n), true) = f (p, true) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      have hne : p - (k : Fin n) ≠ p + 1 := by
        intro heq
        have hcast : p + ((k + 1 : ℕ) : Fin n) = p + 0 := by
          have hp_eq : p = (p + 1) + (k : Fin n) := eq_add_of_sub_eq heq
          calc
            p + ((k + 1 : ℕ) : Fin n) = p + 1 + (k : Fin n) := by
              rw [Nat.cast_add, Nat.cast_one, add_comm (k : Fin n) 1, add_assoc]
            _ = p := hp_eq.symm
            _ = p + 0 := (add_zero p).symm
        exact natCast_fin_ne_zero (Nat.succ_pos k) hk (add_left_cancel hcast)
      have hstep := hf (p - (k : Fin n), true)
      rw [traversePerm_true, if_neg hne] at hstep
      have hidx : p - (k : Fin n) - 1 = p - ((k + 1 : ℕ) : Fin n) := by
        rw [Nat.cast_add, Nat.cast_one, sub_sub]
      rw [hidx] at hstep
      exact hstep.symm.trans (ih (Nat.lt_of_succ_lt hk))
  have htrue : ∀ i : Fin n, f (i, true) = f (p + 1, false) := by
    intro i
    have hk : ((p - i).val : Fin n) = p - i := by
      ext
      simp
    have hi : p - ((p - i).val : Fin n) = i := by
      rw [hk, sub_sub_cancel]
    have h1 := htrue_step (p - i).val (p - i).isLt
    rw [hi] at h1
    exact h1.trans hbridge
  have hall : ∀ u : City n, f u = f (p + 1, false) := by
    rintro ⟨i, b⟩
    cases b
    · exact hfalse i
    · exact htrue i
  exact (hall v).trans (hall w).symm

/-- Each map `f : City n → City n` that is constant along `traversePerm p` has image size `1`. -/
theorem traversePerm_image_card_eq_one {n : ℕ} [NeZero n]
    (p : Fin n) (f : City n → City n)
    (hf : ∀ v : City n, f v = f (traversePerm p v)) :
    (univ.image f).card = 1 := by
  have hconst : ∀ v : City n, f v = f (p + 1, false) := fun v =>
    traversePerm_const_of_invariant p f hf v (p + 1, false)
  have himg : univ.image f = {f (p + 1, false)} := by
    ext y
    simp only [mem_image, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨v, rfl⟩
      exact hconst v
    · intro hy
      exact ⟨(p + 1, false), hy.symm⟩
  rw [himg, card_singleton]

/-- Each step of `traversePerm p` uses a prism edge. -/
theorem traversePerm_adj {n : ℕ} [NeZero n] (p : Fin n) (v : City n) :
    adj v (traversePerm p v) := by
  rcases v with ⟨i, b⟩
  cases b
  · by_cases h : i = p
    · subst h
      simp only [traversePerm_false, if_pos rfl]
      exact Or.inl ⟨rfl, by simp⟩
    · simp only [traversePerm_false, if_neg h]
      exact Or.inr ⟨rfl, Or.inl rfl⟩
  · by_cases h : i = p + 1
    · subst h
      simp only [traversePerm_true, if_pos rfl]
      exact Or.inl ⟨rfl, by simp⟩
    · simp only [traversePerm_true, if_neg h]
      exact Or.inr ⟨rfl, Or.inr (sub_add_cancel i 1)⟩

/-- No vertex obeys `traversePerm p v = v` when `3 ≤ n`. -/
theorem traversePerm_ne_self {n : ℕ} [NeZero n] (hn : 3 ≤ n) (p : Fin n) (v : City n) :
    traversePerm p v ≠ v := by
  rcases v with ⟨i, b⟩
  cases b
  · by_cases h : i = p
    · subst h
      simp
    · simp only [traversePerm_false, if_neg h, ne_eq, Prod.mk.injEq, and_true]
      exact add_one_ne_self hn i
  · by_cases h : i = p + 1
    · subst h
      simp
    · simp only [traversePerm_true, if_neg h, ne_eq, Prod.mk.injEq, and_true]
      intro heq
      have h1 : i = i + 1 := by
        calc
          i = (i - 1) + 1 := (sub_add_cancel i 1).symm
          _ = i + 1 := by rw [heq]
      exact add_one_ne_self hn i h1.symm

/-- Non-edges have zero marginal value in `traversePerm`. -/
theorem traverseMarginal_of_not_adj {n : ℕ} [NeZero n] {v w : City n} (h : ¬adj v w) :
    PooledRounding.factorMarginal (uniformWeight n) traversePerm v w = 0 := by
  unfold PooledRounding.factorMarginal
  apply sum_eq_zero
  intro p _
  have h1 : traversePerm p v ≠ w := fun heq => h (heq ▸ traversePerm_adj p v)
  have h2 : traversePerm p w ≠ v := fun heq => h (adj_symm (heq ▸ traversePerm_adj p w))
  simp [h1, h2]

/-- The diagonal of the marginal matrix of `traversePerm` is `0`. -/
theorem traverseMarginal_diag {n : ℕ} [NeZero n] (hn : 3 ≤ n) (v : City n) :
    PooledRounding.factorMarginal (uniformWeight n) traversePerm v v = 0 :=
  PooledRounding.factorMarginal_diag_zero (uniformWeight n) (traversePerm_ne_self hn) v

/-- Each rung has `2` total traversals across all `p : Fin n`. -/
theorem traverseCount_rung {n : ℕ} [NeZero n] {v w : City n}
    (h1 : v.1 = w.1) (h2 : v.2 ≠ w.2) :
    (∑ p : Fin n,
      ((if traversePerm p v = w then (1 : ℝ) else 0) +
        (if traversePerm p w = v then 1 else 0))) = 2 := by
  rcases v with ⟨i, bv⟩
  rcases w with ⟨j, bw⟩
  dsimp only at h1 h2
  subst h1
  have hpair : ∀ i : Fin n,
      (∑ p : Fin n,
        ((if traversePerm p (i, false) = (i, true) then (1 : ℝ) else 0) +
          (if traversePerm p (i, true) = (i, false) then 1 else 0))) = 2 := by
    intro i
    rw [sum_add_distrib]
    have hft : ∀ p : Fin n, (traversePerm p (i, false) = (i, true)) ↔ p = i := by
      intro p
      by_cases hp : i = p
      · subst hp
        simp
      · simp [hp, Ne.symm hp]
    have htf : ∀ p : Fin n, (traversePerm p (i, true) = (i, false)) ↔ p = i - 1 := by
      intro p
      by_cases hp : i = p + 1
      · have hp' : p = i - 1 := eq_sub_of_add_eq hp.symm
        rw [traversePerm_true, if_pos hp, ← hp]
        simp [hp']
      · have hp' : p ≠ i - 1 := fun heq => hp (eq_add_of_sub_eq heq.symm)
        rw [traversePerm_true, if_neg hp]
        simp [hp']
    simp_rw [hft, htf]
    simp
    norm_num
  cases bv <;> cases bw
  · exact (h2 rfl).elim
  · exact hpair i
  · rw [← hpair i]
    refine sum_congr rfl fun p _ => ?_
    ring
  · exact (h2 rfl).elim

/-- Each rung has marginal weight `2 / n`. -/
theorem traverseMarginal_rung {n : ℕ} [NeZero n] {v w : City n}
    (h1 : v.1 = w.1) (h2 : v.2 ≠ w.2) :
    PooledRounding.factorMarginal (uniformWeight n) traversePerm v w = 2 / (n : ℝ) := by
  unfold PooledRounding.factorMarginal uniformWeight
  rw [← mul_sum, traverseCount_rung h1 h2]
  ring

private theorem sum_ne_indicator {n : ℕ} [NeZero n] (i : Fin n) :
    (∑ p : Fin n, if p = i then (0 : ℝ) else 1) = (n : ℝ) - 1 := by
  have hadd :
      (∑ p : Fin n, if p = i then (1 : ℝ) else 0) +
        (∑ p : Fin n, if p = i then (0 : ℝ) else 1) = (n : ℝ) := by
    rw [← sum_add_distrib]
    have hpt : ∀ p : Fin n,
        ((if p = i then (1 : ℝ) else 0) + (if p = i then (0 : ℝ) else 1)) = 1 := by
      intro p
      by_cases hp : p = i <;> simp [hp]
    simp_rw [hpt]
    simp
  have heq : (∑ p : Fin n, if p = i then (1 : ℝ) else 0) = 1 := by simp
  linarith

/-- Each horizontal edge has `n - 1` total traversals across all `p : Fin n`. -/
theorem traverseCount_horiz {n : ℕ} [NeZero n] (hn : 3 ≤ n) {v w : City n}
    (h2 : v.2 = w.2) (h1 : v.1 + 1 = w.1 ∨ w.1 + 1 = v.1) :
    (∑ p : Fin n,
      ((if traversePerm p v = w then (1 : ℝ) else 0) +
        (if traversePerm p w = v then 1 else 0))) = (n : ℝ) - 1 := by
  have hstep : ∀ (b : Bool) (i : Fin n),
      (∑ p : Fin n,
        ((if traversePerm p (i, b) = (i + 1, b) then (1 : ℝ) else 0) +
          (if traversePerm p (i + 1, b) = (i, b) then 1 else 0))) = (n : ℝ) - 1 := by
    intro b i
    cases b
    · have hf1 : ∀ p : Fin n, (traversePerm p (i, false) = (i + 1, false)) ↔ p ≠ i := by
        intro p
        by_cases hp : i = p
        · subst hp
          simp
        · simp [hp, Ne.symm hp]
      have hf2 : ∀ p : Fin n, traversePerm p (i + 1, false) ≠ (i, false) := by
        intro p
        by_cases hp : i + 1 = p
        · simp [hp]
        · simp only [traversePerm_false, if_neg hp, ne_eq, Prod.mk.injEq, and_true]
          intro heq
          have hbad : (i + 1) + 1 = (i + 1) - 1 := by
            rw [heq, add_sub_cancel_right]
          exact add_one_ne_sub_one hn (i + 1) hbad
      simp_rw [hf1, hf2]
      simp [sum_ne_indicator i]
    · have ht1 : ∀ p : Fin n, traversePerm p (i, true) ≠ (i + 1, true) := by
        intro p
        by_cases hp : i = p + 1
        · simp [hp]
        · simp only [traversePerm_true, if_neg hp, ne_eq, Prod.mk.injEq, and_true]
          exact (add_one_ne_sub_one hn i).symm
      have ht2 : ∀ p : Fin n, (traversePerm p (i + 1, true) = (i, true)) ↔ p ≠ i := by
        intro p
        by_cases hp : i + 1 = p + 1
        · have hpi : p = i := (add_right_cancel hp).symm
          simp [hp, hpi]
        · have hpi : p ≠ i := fun heq => hp (heq ▸ rfl)
          simp [hp, hpi]
      simp_rw [ht1, ht2]
      simp [sum_ne_indicator i]
  rcases v with ⟨i, bv⟩
  rcases w with ⟨j, bw⟩
  dsimp only at h2 h1
  subst h2
  rcases h1 with h1 | h1
  · subst h1
    exact hstep bv i
  · subst h1
    rw [← hstep bv j]
    refine sum_congr rfl fun p _ => ?_
    ring

/-- Each horizontal edge has marginal weight `(n - 1) / n`. -/
theorem traverseMarginal_horiz {n : ℕ} [NeZero n] (hn : 3 ≤ n) {v w : City n}
    (h2 : v.2 = w.2) (h1 : v.1 + 1 = w.1 ∨ w.1 + 1 = v.1) :
    PooledRounding.factorMarginal (uniformWeight n) traversePerm v w =
      ((n : ℝ) - 1) / (n : ℝ) := by
  unfold PooledRounding.factorMarginal uniformWeight
  rw [← mul_sum, traverseCount_horiz hn h2 h1]
  ring

/-- The marginal matrix of `traversePerm` is `α * x n a` or less at each pair. -/
theorem traverseMarginal_le {n : ℕ} [NeZero n] (hn : 3 ≤ n) {a α : ℝ}
    (hhoriz : 2 * (n : ℝ) - 2 ≤ α * (n : ℝ) * (2 - a))
    (hrung : 2 ≤ α * (n : ℝ) * a)
    (v w : City n) :
    PooledRounding.factorMarginal (uniformWeight n) traversePerm v w ≤ α * x n a v w := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  by_cases h1 : v.1 = w.1 ∧ v.2 ≠ w.2
  · rw [traverseMarginal_rung h1.1 h1.2]
    have hx : x n a v w = a := by simp [x, h1]
    rw [hx, div_le_iff₀ hn_pos]
    have hmul : α * a * (n : ℝ) = α * (n : ℝ) * a := by ring
    linarith
  · by_cases h2 : v.2 = w.2 ∧ (v.1 + 1 = w.1 ∨ w.1 + 1 = v.1)
    · rw [traverseMarginal_horiz hn h2.1 h2.2]
      have hx : x n a v w = 1 - a / 2 := by simp [x, h1, h2]
      rw [hx, div_le_iff₀ hn_pos]
      have hmul : α * (1 - a / 2) * (n : ℝ) = α * (n : ℝ) * (2 - a) / 2 := by ring
      linarith
    · have hnot : ¬adj v w := by
        unfold adj
        tauto
      rw [traverseMarginal_of_not_adj hnot, x_zero a v w hnot, mul_zero]

/-- The family `traversePerm` with weights `uniformWeight n` obeys `RailBridge.PartitionBounds`. -/
theorem traversePerm_partitionBounds {n : ℕ} [NeZero n] (hn : 3 ≤ n) {a α : ℝ}
    (hhoriz : 2 * (n : ℝ) - 2 ≤ α * (n : ℝ) * (2 - a))
    (hrung : 2 ≤ α * (n : ℝ) * a) :
    RailBridge.PartitionBounds
      (fun _ : Fin n => (id : City n × City n → City n × City n))
      (fun p => univ.image fun v => (v, traversePerm p v))
      (uniformWeight n)
      (fun e : City n × City n =>
        (α * x n a e.1 e.2 -
          PooledRounding.factorMarginal (uniformWeight n) traversePerm e.1 e.2) / 4) := by
  intro P g hg
  have hlhs :
      (∑ p : Fin n, uniformWeight n p * (((univ.image (g p)).card - 1 : ℕ) : ℝ)) = 0 := by
    apply sum_eq_zero
    intro p _
    have hinv : ∀ v : City n, g p v = g p (traversePerm p v) := fun v =>
      hg p (v, traversePerm p v) (Or.inl (mem_image.mpr ⟨v, mem_univ v, rfl⟩))
    rw [traversePerm_image_card_eq_one p (g p) hinv]
    simp
  rw [hlhs]
  refine sum_nonneg fun e _ => ?_
  have hle := traverseMarginal_le hn hhoriz hrung e.1 e.2
  linarith

/-- A permutation family with equal weights obeys the marginal limit and `RailBridge.PartitionBounds`. -/
theorem exists_traverse_partitionBounds {n : ℕ} [NeZero n] (hn : 3 ≤ n) {a α : ℝ}
    (hhoriz : 2 * (n : ℝ) - 2 ≤ α * (n : ℝ) * (2 - a))
    (hrung : 2 ≤ α * (n : ℝ) * a) :
    ∃ σ : Fin n → Equiv.Perm (City n),
      (∀ p : Fin n, 0 ≤ uniformWeight n p) ∧
      (∑ p : Fin n, uniformWeight n p = 1) ∧
      (∀ v w : City n,
        PooledRounding.factorMarginal (uniformWeight n) σ v w ≤ α * x n a v w) ∧
      RailBridge.PartitionBounds
        (fun _ : Fin n => (id : City n × City n → City n × City n))
        (fun p => univ.image fun v => (v, σ p v))
        (uniformWeight n)
        (fun e : City n × City n =>
          (α * x n a e.1 e.2 -
            PooledRounding.factorMarginal (uniformWeight n) σ e.1 e.2) / 4) :=
  ⟨traversePerm,
    uniformWeight_nonneg n,
    sum_uniformWeight,
    traverseMarginal_le hn hhoriz hrung,
    traversePerm_partitionBounds hn hhoriz hrung⟩

/-- For `n ≥ 3` and `a ∈ [2 / n, 1]`, the ratio `α = (2 * n - 2) / (n * (2 - a))`
obeys `α * n * (2 - a) = 2 * n - 2` and `2 ≤ α * n * a`. -/
theorem sharp_ratio_conditions {n : ℕ} [NeZero n] (hn : 3 ≤ n) {a : ℝ}
    (ha_lo : 2 / (n : ℝ) ≤ a) (ha_hi : a ≤ 1) :
    let α : ℝ := (2 * (n : ℝ) - 2) / ((n : ℝ) * (2 - a))
    α * (n : ℝ) * (2 - a) = 2 * (n : ℝ) - 2 ∧ 2 ≤ α * (n : ℝ) * a := by
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h2a_pos : 0 < 2 - a := by linarith
  have hden_ne : (n : ℝ) * (2 - a) ≠ 0 := mul_ne_zero (ne_of_gt hn_pos) (ne_of_gt h2a_pos)
  constructor
  · rw [mul_assoc, div_mul_cancel₀ _ hden_ne]
  · have hna : 2 ≤ (n : ℝ) * a := by
      have h' := (div_le_iff₀ hn_pos).mp ha_lo
      linarith
    have hmul :
        ((2 * (n : ℝ) - 2) / ((n : ℝ) * (2 - a))) * (n : ℝ) * a =
          (2 * (n : ℝ) - 2) * a / (2 - a) := by
      field_simp [ne_of_gt hn_pos, ne_of_gt h2a_pos]
      ring
    rw [hmul, le_div_iff₀ h2a_pos]
    linarith

/-- Permutation family with `RailBridge.PartitionBounds` at ratio `(2 * n - 2) / (n * (2 - a))`. -/
theorem exists_sharp_partitionBounds {n : ℕ} [NeZero n] (hn : 3 ≤ n) {a : ℝ}
    (ha_lo : 2 / (n : ℝ) ≤ a) (ha_hi : a ≤ 1) :
    let α : ℝ := (2 * (n : ℝ) - 2) / ((n : ℝ) * (2 - a))
    ∃ σ : Fin n → Equiv.Perm (City n),
      (∀ p : Fin n, 0 ≤ uniformWeight n p) ∧
      (∑ p : Fin n, uniformWeight n p = 1) ∧
      (∀ v w : City n,
        PooledRounding.factorMarginal (uniformWeight n) σ v w ≤ α * x n a v w) ∧
      RailBridge.PartitionBounds
        (fun _ : Fin n => (id : City n × City n → City n × City n))
        (fun p => univ.image fun v => (v, σ p v))
        (uniformWeight n)
        (fun e : City n × City n =>
          (α * x n a e.1 e.2 -
            PooledRounding.factorMarginal (uniformWeight n) σ e.1 e.2) / 4) := by
  obtain ⟨heq, hrung⟩ := sharp_ratio_conditions hn ha_lo ha_hi
  exact exists_traverse_partitionBounds hn (le_of_eq heq.symm) hrung

/-- Metric tour cost limit for `x n a` at a ratio `α` that obeys the two inequalities. -/
theorem prism_tour_le {n : ℕ} [NeZero n] (hn : 3 ≤ n) {a α : ℝ}
    (hhoriz : 2 * (n : ℝ) - 2 ≤ α * (n : ℝ) * (2 - a))
    (hrung : 2 ≤ α * (n : ℝ) * a)
    (r : City n) {c : City n → City n → ℝ}
    (hc : ∀ v w, c v w = c w v) (h0 : ∀ v, c v v = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w) :
    ∃ l, TSPRealTours.IsTour r l ∧
      TSPRealTours.pathCost c r l r ≤ α * FractionalCuts.objective c (x n a) := by
  haveI : Nontrivial (City n) := ⟨⟨(0, false), (0, true), by simp⟩⟩
  refine PooledRounding.tour_of_pooled_objective_bound r
    (uniformWeight_nonneg n) sum_uniformWeight traversePerm
    (traversePerm_partitionBounds hn hhoriz hrung) (x := x n a) (ρ := α) ?_ hc h0 htri
  intro v w
  linarith

/-- Metric tour cost limit for `x n a` at ratio `(2 * n - 2) / (n * (2 - a))` when `3 ≤ n` and `a ∈ [2 / n, 1]`. -/
theorem prism_sharp_tour_le {n : ℕ} [NeZero n] (hn : 3 ≤ n) {a : ℝ}
    (ha_lo : 2 / (n : ℝ) ≤ a) (ha_hi : a ≤ 1)
    (r : City n) {c : City n → City n → ℝ}
    (hc : ∀ v w, c v w = c w v) (h0 : ∀ v, c v v = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w) :
    ∃ l, TSPRealTours.IsTour r l ∧
      TSPRealTours.pathCost c r l r ≤
        ((2 * (n : ℝ) - 2) / ((n : ℝ) * (2 - a))) * FractionalCuts.objective c (x n a) := by
  obtain ⟨heq, hrung⟩ := sharp_ratio_conditions hn ha_lo ha_hi
  exact prism_tour_le hn (le_of_eq heq.symm) hrung r hc h0 htri

#print axioms traversePerm_const_of_invariant
#print axioms traversePerm_image_card_eq_one
#print axioms traverseCount_rung
#print axioms traverseCount_horiz
#print axioms traverseMarginal_diag
#print axioms traverseMarginal_le
#print axioms traversePerm_partitionBounds
#print axioms exists_traverse_partitionBounds
#print axioms sharp_ratio_conditions
#print axioms exists_sharp_partitionBounds
#print axioms prism_tour_le
#print axioms prism_sharp_tour_le

end

end PrismBarrier
