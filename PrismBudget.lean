import PrismBase
import PooledRounding

/-!
# Necessary ratio bound on the prism

A family of permutations on `City n` with weights `μ` obeys `RailBridge.PartitionBounds`.
Each permutation with positive weight uses only edges in `adj`.
The partition bound on pairs between different columns gives a lower bound on `α * n * (2 - a)`.
-/

namespace PrismBarrier

open Finset
open scoped BigOperators

/-- Lower bound on `α * n * (2 - a)` for arbitrary edge charges `b`.
For each pair `(v, w)`, the sum `factorMarginal μ σ v w + 2 * (b (v, w) + b (w, v))` is equal to or
less than `α * x n a v w`. -/
theorem necessary_of_symm_dom {n : ℕ} [NeZero n] {I : Type} [Fintype I]
    {μ : I → ℝ} (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i : I, μ i = 1)
    (σ : I → Equiv.Perm (City n)) {b : City n × City n → ℝ} {a α : ℝ}
    (hpb : RailBridge.PartitionBounds
      (fun _ : I => (id : City n × City n → City n × City n))
      (fun i => univ.image fun v => (v, σ i v)) μ b)
    (hdom : ∀ v w,
      PooledRounding.factorMarginal μ σ v w + 2 * (b (v, w) + b (w, v)) ≤ α * x n a v w)
    (hsum : (∑ e ∈ (Finset.univ.filter (fun e : City n × City n => e.1.1 ≠ e.2.1)),
      x n a e.1 e.2) = 2 * (n : ℝ) * (2 - a))
    (hlaw : ∀ τ : Equiv.Perm (City n), (∀ v, adj v (τ v)) →
      ∃ g : City n → City n, (∀ v, g v = g (τ v)) ∧ (∀ v w, v.1 = w.1 → g v = g w) ∧
        2 * n ≤ (Finset.univ.filter (fun v : City n => v.1 ≠ (τ v).1)).card +
          2 * (Finset.univ.image g).card) :
    2 * (n : ℝ) - 2 ≤ α * n * (2 - a) := by
  haveI : Nonempty (City n) := ⟨(⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩, false)⟩
  have hb0 : ∀ e : City n × City n, 0 ≤ b e :=
    PooledRounding.charge_nonneg_of_partitionBounds hpb
  have hadj : ∀ i : I, 0 < μ i → ∀ v : City n, adj v (σ i v) := by
    intro i hμi v
    by_contra hnot
    have hx0 : x n a v (σ i v) = 0 := x_zero a v (σ i v) hnot
    have hle : PooledRounding.factorMarginal μ σ v (σ i v) ≤ 0 := by
      have h1 := hdom v (σ i v)
      rw [hx0, mul_zero] at h1
      linarith [hb0 (v, σ i v), hb0 (σ i v, v)]
    have hge : μ i ≤ PooledRounding.factorMarginal μ σ v (σ i v) := by
      unfold PooledRounding.factorMarginal
      calc
        μ i = μ i * 1 := (mul_one _).symm
        _ ≤ μ i * ((if σ i v = σ i v then (1 : ℝ) else 0) +
              (if σ i (σ i v) = v then 1 else 0)) := by
          apply mul_le_mul_of_nonneg_left _ hμi.le
          simp only [ite_true]
          have h0 : (0 : ℝ) ≤ if σ i (σ i v) = v then 1 else 0 := by
            split_ifs <;> norm_num
          linarith
        _ ≤ ∑ j : I, μ j * ((if σ j v = σ i v then (1 : ℝ) else 0) +
              (if σ j (σ i v) = v then 1 else 0)) := by
          have hterm : ∀ j ∈ (Finset.univ : Finset I),
              0 ≤ μ j * ((if σ j v = σ i v then (1 : ℝ) else 0) +
                (if σ j (σ i v) = v then 1 else 0)) := by
            intro j _
            apply mul_nonneg (hμ0 j)
            split_ifs <;> norm_num
          exact Finset.single_le_sum hterm (Finset.mem_univ i)
    linarith
  have hex : ∀ i : I, ∃ g : City n → City n,
      (∀ v, g v = g (σ i v)) ∧
      (∀ v w, v.1 = w.1 → g v = g w) ∧
      (0 < μ i → 2 * n ≤ (Finset.univ.filter (fun v : City n => v.1 ≠ (σ i v).1)).card +
        2 * (Finset.univ.image g).card) := by
    intro i
    by_cases hμi : 0 < μ i
    · obtain ⟨g, hg1, hg2, hg3⟩ := hlaw (σ i) (hadj i hμi)
      exact ⟨g, hg1, hg2, fun _ => hg3⟩
    · exact ⟨fun _ => (⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩, false),
        fun _ => rfl, fun _ _ _ => rfl, fun h => False.elim (hμi h)⟩
  choose g hg_inv hg_col hg_law using hex
  let P : Finset (City n × City n) :=
    Finset.univ.filter (fun e : City n × City n => e.1.1 ≠ e.2.1)
  have hpart :
      (∑ i : I, μ i * (((Finset.univ.image (g i)).card - 1 : ℕ) : ℝ)) ≤ ∑ e ∈ P, b e := by
    refine hpb P g ?_
    intro i e he
    rcases he with hS | hnotP
    · rcases Finset.mem_image.mp hS with ⟨v, _, hv⟩
      rw [← hv]
      exact hg_inv i v
    · have hcol : e.1.1 = e.2.1 :=
        Classical.byContradiction fun hne => hnotP (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hne⟩)
      exact hg_col i e.1 e.2 hcol
  have hcard_sub : ∀ i : I,
      (((Finset.univ.image (g i)).card - 1 : ℕ) : ℝ) =
        ((Finset.univ.image (g i)).card : ℝ) - 1 := by
    intro i
    have h1 : 1 ≤ (Finset.univ.image (g i)).card :=
      Finset.one_le_card.mpr (Finset.univ_nonempty.image (g i))
    rw [Nat.cast_sub h1, Nat.cast_one]
  have hlhs :
      (∑ i : I, μ i * (((Finset.univ.image (g i)).card - 1 : ℕ) : ℝ)) =
        (∑ i : I, μ i * ((Finset.univ.image (g i)).card : ℝ)) - 1 := by
    simp_rw [hcard_sub, mul_sub, mul_one, Finset.sum_sub_distrib, hμ1]
  let c : City n → City n → ℝ := fun v w => if v.1 ≠ w.1 then 1 else 0
  have hc : ∀ v w, c v w = c w v := by
    intro v w
    simp [c, eq_comm]
  have hmarg_P :
      (∑ e ∈ P, PooledRounding.factorMarginal μ σ e.1 e.2) =
        2 * ∑ i : I, μ i *
          ((Finset.univ.filter (fun v : City n => v.1 ≠ (σ i v).1)).card : ℝ) := by
    have hP_eq :
        (∑ e ∈ P, PooledRounding.factorMarginal μ σ e.1 e.2) =
          2 * FractionalCuts.objective c (PooledRounding.factorMarginal μ σ) := by
      unfold FractionalCuts.objective
      rw [← mul_assoc]
      norm_num
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases h : u.1 = v.1 <;> simp [c, h]
    rw [hP_eq, ← PooledRounding.weighted_factorEdges_cost_eq_objective μ σ hc]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PooledRounding.sum_factorEdges_cost]
    congr 1
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : v.1 ≠ (σ i v).1 <;> simp [c, h]
  have h4b_le :
      4 * ∑ e ∈ P, b e ≤
        2 * (α * (n : ℝ) * (2 - a)) -
          2 * ∑ i : I, μ i *
            ((Finset.univ.filter (fun v : City n => v.1 ≠ (σ i v).1)).card : ℝ) := by
    have hswap : (∑ e ∈ P, b e) = ∑ e ∈ P, b (e.2, e.1) := by
      refine Finset.sum_equiv (Equiv.prodComm (City n) (City n)) ?_ ?_
      · intro e
        simp [P, ne_comm]
      · intro e _
        rfl
    have h4b_eq : 4 * ∑ e ∈ P, b e = ∑ e ∈ P, 2 * (b (e.1, e.2) + b (e.2, e.1)) := by
      calc
        4 * ∑ e ∈ P, b e = 2 * (∑ e ∈ P, b e) + 2 * (∑ e ∈ P, b (e.2, e.1)) := by
          rw [← hswap]
          ring
        _ = ∑ e ∈ P, 2 * (b (e.1, e.2) + b (e.2, e.1)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          ring
    calc
      4 * ∑ e ∈ P, b e = ∑ e ∈ P, 2 * (b (e.1, e.2) + b (e.2, e.1)) := h4b_eq
      _ ≤ ∑ e ∈ P, (α * x n a e.1 e.2 - PooledRounding.factorMarginal μ σ e.1 e.2) := by
        refine Finset.sum_le_sum fun e _ => ?_
        linarith [hdom e.1 e.2]
      _ = α * (∑ e ∈ P, x n a e.1 e.2) - ∑ e ∈ P, PooledRounding.factorMarginal μ σ e.1 e.2 := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = 2 * (α * (n : ℝ) * (2 - a)) -
            2 * ∑ i : I, μ i *
              ((Finset.univ.filter (fun v : City n => v.1 ≠ (σ i v).1)).card : ℝ) := by
        rw [hsum, hmarg_P]
        ring
  have havg :
      2 * (n : ℝ) ≤
        (∑ i : I, μ i * ((Finset.univ.filter (fun v : City n => v.1 ≠ (σ i v).1)).card : ℝ)) +
          2 * ∑ i : I, μ i * ((Finset.univ.image (g i)).card : ℝ) := by
    calc
      2 * (n : ℝ) = (∑ i : I, μ i) * (2 * (n : ℝ)) := by rw [hμ1, one_mul]
      _ = ∑ i : I, μ i * (2 * (n : ℝ)) := Finset.sum_mul _ _ _
      _ ≤ ∑ i : I, μ i *
            (((Finset.univ.filter (fun v : City n => v.1 ≠ (σ i v).1)).card : ℝ) +
              2 * ((Finset.univ.image (g i)).card : ℝ)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hμi : 0 < μ i
        · apply mul_le_mul_of_nonneg_left _ hμi.le
          exact_mod_cast hg_law i hμi
        · have hμ0i : μ i = 0 := le_antisymm (not_lt.mp hμi) (hμ0 i)
          simp [hμ0i]
      _ = (∑ i : I, μ i * ((Finset.univ.filter (fun v : City n => v.1 ≠ (σ i v).1)).card : ℝ)) +
            2 * ∑ i : I, μ i * ((Finset.univ.image (g i)).card : ℝ) := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
  linarith

/-- Lower bound on `α * n * (2 - a)` for edge charges `b` with
`factorMarginal μ σ v w + 4 * b (v, w) ≤ α * x n a v w`. -/
theorem necessary_of_dom {n : ℕ} [NeZero n] {I : Type} [Fintype I]
    {μ : I → ℝ} (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i : I, μ i = 1)
    (σ : I → Equiv.Perm (City n)) {b : City n × City n → ℝ} {a α : ℝ}
    (hpb : RailBridge.PartitionBounds
      (fun _ : I => (id : City n × City n → City n × City n))
      (fun i => univ.image fun v => (v, σ i v)) μ b)
    (hdom : ∀ v w, PooledRounding.factorMarginal μ σ v w + 4 * b (v, w) ≤ α * x n a v w)
    (hsum : (∑ e ∈ (Finset.univ.filter (fun e : City n × City n => e.1.1 ≠ e.2.1)),
      x n a e.1 e.2) = 2 * (n : ℝ) * (2 - a))
    (hlaw : ∀ τ : Equiv.Perm (City n), (∀ v, adj v (τ v)) →
      ∃ g : City n → City n, (∀ v, g v = g (τ v)) ∧ (∀ v w, v.1 = w.1 → g v = g w) ∧
        2 * n ≤ (Finset.univ.filter (fun v : City n => v.1 ≠ (τ v).1)).card +
          2 * (Finset.univ.image g).card) :
    2 * (n : ℝ) - 2 ≤ α * n * (2 - a) := by
  refine necessary_of_symm_dom hμ0 hμ1 σ hpb ?_ hsum hlaw
  intro v w
  have h1 := hdom v w
  have h2 := hdom w v
  rw [PooledRounding.factorMarginal_symm μ σ w v, x_symm a w v] at h2
  linarith

/-- Lower bound on `α * n * (2 - a)` for the free marginal charges
`(α * x n a e.1 e.2 - factorMarginal μ σ e.1 e.2) / 4`. -/
theorem necessary {n : ℕ} [NeZero n] {I : Type} [Fintype I]
    {μ : I → ℝ} (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i : I, μ i = 1)
    (σ : I → Equiv.Perm (City n)) {a α : ℝ}
    (hpb : RailBridge.PartitionBounds
      (fun _ : I => (id : City n × City n → City n × City n))
      (fun i => univ.image fun v => (v, σ i v)) μ
      (fun e => (α * x n a e.1 e.2 - PooledRounding.factorMarginal μ σ e.1 e.2) / 4))
    (hsum : (∑ e ∈ (Finset.univ.filter (fun e : City n × City n => e.1.1 ≠ e.2.1)),
      x n a e.1 e.2) = 2 * (n : ℝ) * (2 - a))
    (hlaw : ∀ τ : Equiv.Perm (City n), (∀ v, adj v (τ v)) →
      ∃ g : City n → City n, (∀ v, g v = g (τ v)) ∧ (∀ v w, v.1 = w.1 → g v = g w) ∧
        2 * n ≤ (Finset.univ.filter (fun v : City n => v.1 ≠ (τ v).1)).card +
          2 * (Finset.univ.image g).card) :
    2 * (n : ℝ) - 2 ≤ α * n * (2 - a) := by
  refine necessary_of_dom hμ0 hμ1 σ hpb ?_ hsum hlaw
  intro v w
  linarith

#print axioms necessary_of_symm_dom
#print axioms necessary_of_dom
#print axioms necessary

end PrismBarrier
