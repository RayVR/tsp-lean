import LegRing
import LegCost
import ParityCharacter

/-!
# Edge budgets on a ring of tight legs

A subtour point has tight upper cuts on each block in a ring of `n` blocks with `3 ≤ n`.
The metric tour bound from `TightChain.leg_ring` gives one common distribution of even states
with connected completions.
For each ordered pair, the mean state use plus two times the mean completion use is
not more than the edge budget.
-/

namespace TightChain

open Finset
open scoped BigOperators

/-- The ordered pair budgets give the objective plus `1 / n` times the internal fractional cost. -/
theorem leg_budget_sum {n : ℕ} [NeZero n] {W : Fin n → Type} [∀ i, Fintype (W i)]
    (x c : (Σ i, W i) → (Σ i, W i) → ℝ) :
    (∑ e : (Σ i, W i) × (Σ i, W i),
      ((x e.1 e.2 / 2) * (if e.1.1 = e.2.1 then 1 + 1 / (n : ℝ) else 1)) * c e.1 e.2) =
    FractionalCuts.objective c x +
      (1 / (n : ℝ)) *
        (∑ i, (1 / 2 : ℝ) * ∑ u : W i, ∑ v : W i, c ⟨i, u⟩ ⟨i, v⟩ * x ⟨i, u⟩ ⟨i, v⟩) := by
  have hterm : ∀ e : (Σ i, W i) × (Σ i, W i),
      ((x e.1 e.2 / 2) * (if e.1.1 = e.2.1 then 1 + 1 / (n : ℝ) else 1)) * c e.1 e.2 =
        (1 / 2 : ℝ) * (c e.1 e.2 * x e.1 e.2) +
          if e.1.1 = e.2.1 then (1 / (n : ℝ)) * ((1 / 2 : ℝ) * (c e.1 e.2 * x e.1 e.2)) else 0 := by
    intro e
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun e _ => hterm e, Finset.sum_add_distrib]
  congr 1
  · unfold FractionalCuts.objective
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
  · rw [Fintype.sum_prod_type, Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_sigma]
    have hinner : ∀ j : Fin n,
        (∑ v : W j,
          if i = j then (1 / (n : ℝ)) * ((1 / 2 : ℝ) * (c ⟨i, u⟩ ⟨j, v⟩ * x ⟨i, u⟩ ⟨j, v⟩))
          else 0) =
        if i = j then
          ∑ v : W j, (1 / (n : ℝ)) * ((1 / 2 : ℝ) * (c ⟨i, u⟩ ⟨j, v⟩ * x ⟨i, u⟩ ⟨j, v⟩))
        else 0 := by
      intro j
      split_ifs <;> simp
    simp_rw [hinner]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ i), Finset.mul_sum, Finset.mul_sum]

/-- Give one common distribution of even states with connected completions on a ring of `n`
tight legs with `3 ≤ n`.
For each ordered pair, the mean state use plus two times the mean completion use is
not more than `(x e.1 e.2 / 2) * (if e.1.1 = e.2.1 then 1 + 1 / n else 1)`. -/
theorem leg_budget {n : ℕ} [NeZero n] {W : Fin n → Type} [∀ i, Fintype (W i)]
    [∀ i, LinearOrder (W i)] [∀ i, OrderTop (W i)]
    {x : (Σ i, W i) → (Σ i, W i) → ℝ} (hn : 3 ≤ n) (hx : FractionalCuts.SubtourFeasible x)
    (hs : ∀ i j (u : W i) (v : W j), i ≠ j → i + 1 ≠ j → j + 1 ≠ i → x ⟨i, u⟩ ⟨j, v⟩ = 0)
    (ht : ∀ i (w : W i), FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (r : Σ i, W i) :
    ∃ (A : Type) (_ : Fintype A) (p : A → ℝ)
      (S F : A → Finset ((Σ i, W i) × (Σ i, W i))),
      (∀ a, 0 ≤ p a) ∧
      (∑ a, p a = 1) ∧
      (∀ a, RailBridge.EvenState id (S a)) ∧
      (∀ a, RailBridge.Connected id (S a ∪ F a)) ∧
      ∀ e : (Σ i, W i) × (Σ i, W i),
        RailBridge.Use p S e + 2 * RailBridge.Use p F e ≤
          (x e.1 e.2 / 2) * (if e.1.1 = e.2.1 then 1 + 1 / (n : ℝ) else 1) := by
  haveI : Nontrivial (Σ i, W i) :=
    ⟨⟨⟨0, ⊤⟩, ⟨0 + 1, ⊤⟩, fun h => PrismBarrier.add_one_ne_self hn 0 (congrArg Sigma.fst h).symm⟩⟩
  let b : (Σ i, W i) × (Σ i, W i) → ℝ :=
    fun e => (x e.1 e.2 / 2) * (if e.1.1 = e.2.1 then 1 + 1 / (n : ℝ) else 1)
  have hall : RailBridge.Connected
      (id : (Σ i, W i) × (Σ i, W i) → (Σ i, W i) × (Σ i, W i)) Finset.univ :=
    fun f hf u v => hf (u, v) (Finset.mem_univ _)
  have hb : ∀ e, 0 ≤ b e := by
    intro e
    refine mul_nonneg (div_nonneg (hx.nonneg e.1 e.2) (by norm_num)) ?_
    split_ifs <;> positivity
  have htour :
      ∀ c : (Σ i, W i) → (Σ i, W i) → ℝ,
        (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
        (∀ u v, 0 ≤ c u v) → (∀ u v w, c u w ≤ c u v + c v w) →
        ∃ l, TSPRealTours.IsTour r l ∧
          TSPRealTours.pathCost c r l r ≤ ∑ e, b e * c (id e).1 (id e).2 := by
    intro c hc h0 _ htri
    obtain ⟨l, hl, hcost⟩ := leg_ring hn hx hs ht r hc h0 htri
    refine ⟨l, hl, hcost.trans_eq ?_⟩
    have hsum :
        (∑ e, b e * c (id e).1 (id e).2) =
          FractionalCuts.objective c x +
            (1 / (n : ℝ)) *
              (∑ i, (1 / 2 : ℝ) * ∑ u : W i, ∑ v : W i, c ⟨i, u⟩ ⟨i, v⟩ * x ⟨i, u⟩ ⟨i, v⟩) :=
      leg_budget_sum x c
    rw [hsum, leg_objective hn hx.symm hs hc]
    ring
  obtain ⟨A, hA, q, T, hq, hq1, heven, hpb⟩ :=
    (RailBridge.metric_iff_parity (g := id) r hall hb).mp htour
  obtain ⟨J, hJ, z, G, hz, hz1, hconn, hcap⟩ :=
    (RailBridge.parity_bounds_completion hall hq).mp hpb
  let p : A × J → ℝ := fun aj => q aj.1 * z aj.2
  let S : A × J → Finset ((Σ i, W i) × (Σ i, W i)) := fun aj => T aj.1
  let F : A × J → Finset ((Σ i, W i) × (Σ i, W i)) := fun aj => G aj.2 aj.1
  refine ⟨A × J, inferInstance, p, S, F, ?_, ?_, ?_, ?_, ?_⟩
  · intro aj
    exact mul_nonneg (hq aj.1) (hz aj.2)
  · simp only [p, Fintype.sum_prod_type, ← Finset.mul_sum, hz1, mul_one, hq1]
  · intro aj
    exact heven aj.1
  · intro aj
    exact hconn aj.2 aj.1
  · intro e
    have hS : RailBridge.Use p S e = RailBridge.Use q T e := by
      unfold RailBridge.Use
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases he : e ∈ T a
      · simp only [S, p, he, ↓reduceIte, ← Finset.mul_sum, hz1, mul_one]
      · simp [S, he]
    have hF : RailBridge.Use p F e = ∑ j, z j * RailBridge.Use q (G j) e := by
      unfold RailBridge.Use
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases he : e ∈ G j a <;> simp [F, p, he, mul_comm]
    rw [hS, hF]
    exact hcap e

#print axioms leg_budget_sum
#print axioms leg_budget

end TightChain
