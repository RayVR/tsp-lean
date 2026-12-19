import LegRing
import LegCost

/-!
# Metric tour bounds for tight leg rings and three tight chains

This file gives metric tour bounds from `leg_ring` and `leg_objective`.
For `3 ≤ n` blocks with adjacent support, the tour cost has a cost-sensitive bound.
This bound is `(1 + 1 / n)` times the LP objective minus `1 / n` times the cost of edges between
blocks.
For `n = 3`, each pair of blocks is adjacent.
This case permits arbitrary support.
Each symmetric metric gives a tour with cost not more than `4 / 3` times the LP objective.
Each positive symmetric metric gives a strict bound.
-/

namespace TightChain

open Finset
open scoped BigOperators

private lemma metric_nonneg {V : Type*} {c : V → V → ℝ}
    (hc : ∀ u v, c u v = c v u) (h0 : ∀ u, c u u = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w) (u v : V) :
    0 ≤ c u v := by
  have h := htri u v u
  rw [h0 u, hc v u] at h
  linarith

private lemma objective_eq_internal_add_between {n : ℕ} {W : Fin n → Type}
    [∀ i, Fintype (W i)] (c x : (Σ i, W i) → (Σ i, W i) → ℝ) :
    FractionalCuts.objective c x =
      (∑ i, (1 / 2 : ℝ) * ∑ u : W i, ∑ v : W i, c ⟨i, u⟩ ⟨i, v⟩ * x ⟨i, u⟩ ⟨i, v⟩) +
      (1 / 2 : ℝ) * ∑ a : Σ i, W i, ∑ b : Σ i, W i,
        if a.1 ≠ b.1 then c a b * x a b else 0 := by
  have hsplit :
      (∑ a : Σ i, W i, ∑ b : Σ i, W i, c a b * x a b) =
        (∑ a : Σ i, W i, ∑ b : Σ i, W i, if a.1 = b.1 then c a b * x a b else 0) +
        (∑ a : Σ i, W i, ∑ b : Σ i, W i, if a.1 ≠ b.1 then c a b * x a b else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases h : a.1 = b.1 <;> simp [h]
  have hsame :
      (∑ a : Σ i, W i, ∑ b : Σ i, W i, if a.1 = b.1 then c a b * x a b else 0) =
        ∑ i : Fin n, ∑ u : W i, ∑ v : W i, c ⟨i, u⟩ ⟨i, v⟩ * x ⟨i, u⟩ ⟨i, v⟩ := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_sigma, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  unfold FractionalCuts.objective
  rw [hsplit, hsame, mul_add, Finset.mul_sum]

private lemma between_blocks_cost_nonneg {n : ℕ} {W : Fin n → Type}
    [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] {x c : (Σ i, W i) → (Σ i, W i) → ℝ}
    (hx : FractionalCuts.SubtourFeasible x)
    (hc : ∀ u v, c u v = c v u) (h0 : ∀ u, c u u = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w) :
    0 ≤ (1 / 2 : ℝ) * ∑ a : Σ i, W i, ∑ b : Σ i, W i,
      if a.1 ≠ b.1 then c a b * x a b else 0 := by
  refine mul_nonneg (by norm_num) ?_
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  split_ifs
  · exact mul_nonneg (metric_nonneg hc h0 htri a b) (hx.nonneg a b)
  · exact le_rfl

private lemma between_blocks_cost_pos {n : ℕ} [NeZero n] {W : Fin n → Type}
    [∀ i, Fintype (W i)] [∀ i, LinearOrder (W i)] [∀ i, OrderTop (W i)]
    {x c : (Σ i, W i) → (Σ i, W i) → ℝ} (hn : 3 ≤ n)
    (hx : FractionalCuts.SubtourFeasible x)
    (hpos : ∀ u v, u ≠ v → 0 < c u v) :
    0 < (1 / 2 : ℝ) * ∑ a : Σ i, W i, ∑ b : Σ i, W i,
      if a.1 ≠ b.1 then c a b * x a b else 0 := by
  let B0 : Finset (Σ k, W k) :=
    Finset.univ.image (Sigma.mk (0 : Fin n) : W 0 → Σ k, W k)
  have hne : B0.Nonempty :=
    ⟨⟨0, ⊤⟩, Finset.mem_image.mpr ⟨⊤, Finset.mem_univ ⊤, rfl⟩⟩
  have huniv : B0 ≠ Finset.univ := by
    intro h
    have hmem : (⟨(0 : Fin n) + 1, ⊤⟩ : Σ k, W k) ∈ B0 := by
      rw [h]
      exact Finset.mem_univ _
    rcases Finset.mem_image.mp hmem with ⟨u, _, hu⟩
    exact PrismBarrier.add_one_ne_self hn 0 (congrArg Sigma.fst hu).symm
  have hcut : 2 ≤ FractionalCuts.cutWeight x B0 := hx.subtour B0 hne huniv
  have hex : ∃ a ∈ B0, ∃ b ∈ B0ᶜ, 0 < x a b := by
    by_contra h
    push_neg at h
    have hle : FractionalCuts.cutWeight x B0 ≤ 0 :=
      Finset.sum_nonpos fun a ha => Finset.sum_nonpos fun b hb => h a ha b hb
    linarith
  rcases hex with ⟨a, ha, b, hb, hxab⟩
  rcases Finset.mem_image.mp ha with ⟨u, _, rfl⟩
  have hab1 : (0 : Fin n) ≠ b.1 := by
    rcases b with ⟨j, v⟩
    intro h0j
    subst h0j
    exact (Finset.mem_compl.mp hb) (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)
  have hab : (⟨0, u⟩ : Σ k, W k) ≠ b := fun h => hab1 (congrArg Sigma.fst h)
  have hterm_nonneg : ∀ p q : Σ k, W k,
      0 ≤ if p.1 ≠ q.1 then c p q * x p q else 0 := by
    intro p q
    split_ifs with hpq
    · have hne_pq : p ≠ q := fun h => hpq (congrArg Sigma.fst h)
      exact mul_nonneg (le_of_lt (hpos p q hne_pq)) (hx.nonneg p q)
    · exact le_rfl
  have hterm_pos : 0 < c ⟨0, u⟩ b * x ⟨0, u⟩ b := mul_pos (hpos ⟨0, u⟩ b hab) hxab
  have hsum_ge :
      c ⟨0, u⟩ b * x ⟨0, u⟩ b ≤
        ∑ p : Σ i, W i, ∑ q : Σ i, W i, if p.1 ≠ q.1 then c p q * x p q else 0 := by
    calc
      c ⟨0, u⟩ b * x ⟨0, u⟩ b
          = if (⟨0, u⟩ : Σ k, W k).1 ≠ b.1 then c ⟨0, u⟩ b * x ⟨0, u⟩ b else 0 := by
              simp [hab1]
      _ ≤ ∑ q : Σ i, W i, if (⟨0, u⟩ : Σ k, W k).1 ≠ q.1 then c ⟨0, u⟩ q * x ⟨0, u⟩ q else 0 :=
            Finset.single_le_sum (fun q _ => hterm_nonneg ⟨0, u⟩ q) (Finset.mem_univ b)
      _ ≤ ∑ p : Σ i, W i, ∑ q : Σ i, W i, if p.1 ≠ q.1 then c p q * x p q else 0 :=
            Finset.single_le_sum
              (fun p _ => Finset.sum_nonneg fun q _ => hterm_nonneg p q)
              (Finset.mem_univ (⟨0, u⟩ : Σ i, W i))
  linarith

/-- Give a metric tour on a ring of `n` tight legs with `3 ≤ n`.
The bound is `(1 + 1 / n)` times the LP objective minus `1 / n` times the cost of edges between
blocks. -/
theorem leg_ring_bound_strong {n : ℕ} [NeZero n] {W : Fin n → Type} [∀ i, Fintype (W i)]
    [∀ i, LinearOrder (W i)] [∀ i, OrderTop (W i)]
    {x : (Σ i, W i) → (Σ i, W i) → ℝ} (hn : 3 ≤ n) (hx : FractionalCuts.SubtourFeasible x)
    (hs : ∀ i j (u : W i) (v : W j), i ≠ j → i + 1 ≠ j → j + 1 ≠ i → x ⟨i, u⟩ ⟨j, v⟩ = 0)
    (ht : ∀ i (w : W i), FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (r : Σ i, W i) {c : (Σ i, W i) → (Σ i, W i) → ℝ} (hc : ∀ u v, c u v = c v u)
    (h0 : ∀ u, c u u = 0) (htri : ∀ u v w, c u w ≤ c u v + c v w) :
    ∃ l, TSPRealTours.IsTour r l ∧ TSPRealTours.pathCost c r l r ≤
      (1 + 1 / (n : ℝ)) * FractionalCuts.objective c x -
        (1 / (n : ℝ)) * ((1 / 2 : ℝ) * ∑ a : Σ i, W i, ∑ b : Σ i, W i,
          if a.1 ≠ b.1 then c a b * x a b else 0) := by
  obtain ⟨l, htour, hcost⟩ := leg_ring hn hx hs ht r hc h0 htri
  have hobj := leg_objective hn hx.symm hs hc
  have hbet := objective_eq_internal_add_between c x
  refine ⟨l, htour, ?_⟩
  have hbridge_eq :
      (∑ i, ∑ u : W i, ∑ w : W (i + 1), x ⟨i, u⟩ ⟨i + 1, w⟩ * c ⟨i, u⟩ ⟨i + 1, w⟩) =
        (1 / 2 : ℝ) * ∑ a : Σ i, W i, ∑ b : Σ i, W i,
          if a.1 ≠ b.1 then c a b * x a b else 0 := by
    linarith
  have halg :
      (1 + 1 / (n : ℝ)) *
          (∑ i, (1 / 2 : ℝ) * ∑ u : W i, ∑ v : W i, c ⟨i, u⟩ ⟨i, v⟩ * x ⟨i, u⟩ ⟨i, v⟩) +
        (∑ i, ∑ u : W i, ∑ w : W (i + 1), x ⟨i, u⟩ ⟨i + 1, w⟩ * c ⟨i, u⟩ ⟨i + 1, w⟩) =
      (1 + 1 / (n : ℝ)) * FractionalCuts.objective c x -
        (1 / (n : ℝ)) * ((1 / 2 : ℝ) * ∑ a : Σ i, W i, ∑ b : Σ i, W i,
          if a.1 ≠ b.1 then c a b * x a b else 0) := by
    rw [hobj, hbridge_eq]
    ring
  linarith

/-- Give a metric tour on a ring of `n` tight legs with `3 ≤ n`.
The tour cost is not more than `(1 + 1 / n)` times the Held-Karp LP objective. -/
theorem leg_ring_bound {n : ℕ} [NeZero n] {W : Fin n → Type} [∀ i, Fintype (W i)]
    [∀ i, LinearOrder (W i)] [∀ i, OrderTop (W i)]
    {x : (Σ i, W i) → (Σ i, W i) → ℝ} (hn : 3 ≤ n) (hx : FractionalCuts.SubtourFeasible x)
    (hs : ∀ i j (u : W i) (v : W j), i ≠ j → i + 1 ≠ j → j + 1 ≠ i → x ⟨i, u⟩ ⟨j, v⟩ = 0)
    (ht : ∀ i (w : W i), FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (r : Σ i, W i) {c : (Σ i, W i) → (Σ i, W i) → ℝ} (hc : ∀ u v, c u v = c v u)
    (h0 : ∀ u, c u u = 0) (htri : ∀ u v w, c u w ≤ c u v + c v w) :
    ∃ l, TSPRealTours.IsTour r l ∧ TSPRealTours.pathCost c r l r ≤
      (1 + 1 / (n : ℝ)) * FractionalCuts.objective c x := by
  obtain ⟨l, htour, hcost⟩ := leg_ring_bound_strong hn hx hs ht r hc h0 htri
  have hbet := between_blocks_cost_nonneg hx hc h0 htri
  have hinv : 0 ≤ (1 / (n : ℝ)) := by positivity
  have hsub :
      0 ≤ (1 / (n : ℝ)) * ((1 / 2 : ℝ) * ∑ a : Σ i, W i, ∑ b : Σ i, W i,
        if a.1 ≠ b.1 then c a b * x a b else 0) :=
    mul_nonneg hinv hbet
  exact ⟨l, htour, by linarith⟩

/-- Give a strict metric tour bound on a ring of `n` tight legs with `3 ≤ n` for a positive metric.
The tour cost is less than `(1 + 1 / n)` times the Held-Karp LP objective. -/
theorem leg_ring_bound_strict {n : ℕ} [NeZero n] {W : Fin n → Type} [∀ i, Fintype (W i)]
    [∀ i, LinearOrder (W i)] [∀ i, OrderTop (W i)]
    {x : (Σ i, W i) → (Σ i, W i) → ℝ} (hn : 3 ≤ n) (hx : FractionalCuts.SubtourFeasible x)
    (hs : ∀ i j (u : W i) (v : W j), i ≠ j → i + 1 ≠ j → j + 1 ≠ i → x ⟨i, u⟩ ⟨j, v⟩ = 0)
    (ht : ∀ i (w : W i), FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (r : Σ i, W i) {c : (Σ i, W i) → (Σ i, W i) → ℝ} (hc : ∀ u v, c u v = c v u)
    (h0 : ∀ u, c u u = 0) (htri : ∀ u v w, c u w ≤ c u v + c v w)
    (hpos : ∀ u v, u ≠ v → 0 < c u v) :
    ∃ l, TSPRealTours.IsTour r l ∧ TSPRealTours.pathCost c r l r <
      (1 + 1 / (n : ℝ)) * FractionalCuts.objective c x := by
  obtain ⟨l, htour, hcost⟩ := leg_ring_bound_strong hn hx hs ht r hc h0 htri
  have hbet := between_blocks_cost_pos hn hx hpos
  have hinv : 0 < (1 / (n : ℝ)) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_pos zero_lt_one hn_pos
  have hsub :
      0 < (1 / (n : ℝ)) * ((1 / 2 : ℝ) * ∑ a : Σ i, W i, ∑ b : Σ i, W i,
        if a.1 ≠ b.1 then c a b * x a b else 0) :=
    mul_pos hinv hbet
  exact ⟨l, htour, by linarith⟩

private lemma fin3_adj : ∀ i j : Fin 3, i ≠ j → j = i + 1 ∨ i = j + 1 := by
  decide

private lemma fin3_no_nonadj {W : Fin 3 → Type} {x : (Σ i, W i) → (Σ i, W i) → ℝ}
    (i j : Fin 3) (u : W i) (v : W j) (h1 : i ≠ j) (h2 : i + 1 ≠ j) (h3 : j + 1 ≠ i) :
    x ⟨i, u⟩ ⟨j, v⟩ = 0 := by
  rcases fin3_adj i j h1 with h | h
  · exact absurd h.symm h2
  · exact absurd h.symm h3

/-- Give a metric tour for three tight chains with no support condition.
The bound is `4 / 3` times the LP objective minus `1 / 3` times the cost of edges between blocks. -/
theorem three_chains_four_thirds_strong {W : Fin 3 → Type} [∀ i, Fintype (W i)]
    [∀ i, LinearOrder (W i)] [∀ i, OrderTop (W i)]
    {x : (Σ i, W i) → (Σ i, W i) → ℝ} (hx : FractionalCuts.SubtourFeasible x)
    (ht : ∀ i (w : W i), FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (r : Σ i, W i) {c : (Σ i, W i) → (Σ i, W i) → ℝ} (hc : ∀ u v, c u v = c v u)
    (h0 : ∀ u, c u u = 0) (htri : ∀ u v w, c u w ≤ c u v + c v w) :
    ∃ l, TSPRealTours.IsTour r l ∧ TSPRealTours.pathCost c r l r ≤
      (4 / 3 : ℝ) * FractionalCuts.objective c x -
        (1 / 3 : ℝ) * ((1 / 2 : ℝ) * ∑ a : Σ i, W i, ∑ b : Σ i, W i,
          if a.1 ≠ b.1 then c a b * x a b else 0) := by
  obtain ⟨l, htour, hcost⟩ :=
    leg_ring_bound_strong (n := 3) (by decide) hx fin3_no_nonadj ht r hc h0 htri
  exact ⟨l, htour, by norm_num at hcost ⊢; linarith⟩

/-- Give a metric tour for three tight chains with no support condition.
The tour cost is not more than `4 / 3` times the Held-Karp LP objective. -/
theorem three_chains_four_thirds {W : Fin 3 → Type} [∀ i, Fintype (W i)]
    [∀ i, LinearOrder (W i)] [∀ i, OrderTop (W i)]
    {x : (Σ i, W i) → (Σ i, W i) → ℝ} (hx : FractionalCuts.SubtourFeasible x)
    (ht : ∀ i (w : W i), FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (r : Σ i, W i) {c : (Σ i, W i) → (Σ i, W i) → ℝ} (hc : ∀ u v, c u v = c v u)
    (h0 : ∀ u, c u u = 0) (htri : ∀ u v w, c u w ≤ c u v + c v w) :
    ∃ l, TSPRealTours.IsTour r l ∧ TSPRealTours.pathCost c r l r ≤
      (4 / 3 : ℝ) * FractionalCuts.objective c x := by
  obtain ⟨l, htour, hcost⟩ :=
    leg_ring_bound (n := 3) (by decide) hx fin3_no_nonadj ht r hc h0 htri
  exact ⟨l, htour, by norm_num at hcost ⊢; linarith⟩

/-- Give a strict metric tour bound for three tight chains with a positive metric and no support
condition.
The tour cost is less than `4 / 3` times the Held-Karp LP objective. -/
theorem three_chains_four_thirds_strict {W : Fin 3 → Type} [∀ i, Fintype (W i)]
    [∀ i, LinearOrder (W i)] [∀ i, OrderTop (W i)]
    {x : (Σ i, W i) → (Σ i, W i) → ℝ} (hx : FractionalCuts.SubtourFeasible x)
    (ht : ∀ i (w : W i), FractionalCuts.cutWeight x
      ((Finset.univ.filter fun t : W i => w ≤ t).image (Sigma.mk i : W i → Σ k, W k)) = 2)
    (r : Σ i, W i) {c : (Σ i, W i) → (Σ i, W i) → ℝ} (hc : ∀ u v, c u v = c v u)
    (h0 : ∀ u, c u u = 0) (htri : ∀ u v w, c u w ≤ c u v + c v w)
    (hpos : ∀ u v, u ≠ v → 0 < c u v) :
    ∃ l, TSPRealTours.IsTour r l ∧ TSPRealTours.pathCost c r l r <
      (4 / 3 : ℝ) * FractionalCuts.objective c x := by
  obtain ⟨l, htour, hcost⟩ :=
    leg_ring_bound_strict (n := 3) (by decide) hx fin3_no_nonadj ht r hc h0 htri hpos
  exact ⟨l, htour, by norm_num at hcost ⊢; linarith⟩

#print axioms leg_ring_bound_strong
#print axioms leg_ring_bound
#print axioms leg_ring_bound_strict
#print axioms three_chains_four_thirds_strong
#print axioms three_chains_four_thirds
#print axioms three_chains_four_thirds_strict

end TightChain
