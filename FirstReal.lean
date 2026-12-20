import FirstPairs
import PricedForest
import ParityMixture
import TightPooled

/-!
# Partition density for a subtour point

Each fiber of a map gives a cut when the image has two or more elements.
The subtour condition gives a cut weight of two or more on each fiber.
The sum of the fiber cuts gives the partition inequality with factor `1 - 1 / n`.
-/

namespace RailBridge

open Finset FractionalCuts

private lemma one_sub_inv_card_nonneg {V : Type} [Fintype V] [Nonempty V] :
    (0 : ℝ) ≤ 1 - 1 / (Fintype.card V : ℝ) := by
  have hn : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := V)
  have hdiv : 1 / (Fintype.card V : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hn
  linarith

private lemma parts_sub_one_le_scale {m n : ℝ} (hn : 0 < n) (hmn : m ≤ n) :
    m - 1 ≤ (1 - 1 / n) * m := by
  have hdiv : m / n ≤ 1 := (div_le_one hn).mpr hmn
  have heq : (1 - 1 / n) * m = m - m / n := by ring
  linarith

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]

omit [Nonempty V] in
/-- Each part of a nontrivial partition contributes one unit of edge weight. -/
theorem subtour_class_weight {x : V → V → ℝ} (hx : SubtourFeasible x)
    (P : Finset (V × V)) (f : V → V) (h : ∀ e ∉ P, f e.1 = f e.2)
    (hQ : 1 < (univ.image f).card) :
    ((univ.image f).card : ℝ) ≤ ∑ e ∈ P, x e.1 e.2 / 2 := by
  let Q := univ.image f
  change 2 ≤ Q.card at hQ
  have hcut (q : V) (hq : q ∈ Q) :
      2 ≤ cutWeight x (univ.filter fun v => f v = q) := by
    let A : Finset V := univ.filter fun v => f v = q
    have hAne : A.Nonempty := by
      obtain ⟨u, _, rfl⟩ := mem_image.mp hq
      exact ⟨u, by simp [A]⟩
    have hAuniv : A ≠ univ := by
      obtain ⟨q₁, hq₁, q₂, hq₂, hq₁₂⟩ := one_lt_card.mp (by omega : 1 < Q.card)
      have hother : ∃ q' ∈ Q, q' ≠ q := by
        by_cases h1 : q₁ = q
        · exact ⟨q₂, hq₂, fun hEq => hq₁₂ (h1.trans hEq.symm)⟩
        · exact ⟨q₁, hq₁, h1⟩
      obtain ⟨q', hq', hne⟩ := hother
      obtain ⟨v, _, rfl⟩ := mem_image.mp hq'
      intro hEq
      have hv : v ∈ A := hEq ▸ mem_univ v
      exact hne (mem_filter.mp hv).2
    exact hx.subtour A hAne hAuniv
  have hsum_cut :
      2 * (Q.card : ℝ) ≤
        ∑ e ∈ univ.filter (fun e : V × V => f e.1 ≠ f e.2), x e.1 e.2 := by
    rw [← PricedForest.sum_cutWeight_fibers x f]
    calc
      2 * (Q.card : ℝ) = ∑ _q ∈ Q, (2 : ℝ) := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ q ∈ Q, cutWeight x (univ.filter fun v => f v = q) :=
        sum_le_sum fun q hq => hcut q hq
  have hsub : (univ.filter fun e : V × V => f e.1 ≠ f e.2) ⊆ P := by
    intro e he
    have hne : f e.1 ≠ f e.2 := (mem_filter.mp he).2
    by_contra heP
    exact hne (h e heP)
  have hle :
      (∑ e ∈ univ.filter (fun e : V × V => f e.1 ≠ f e.2), x e.1 e.2) ≤
        ∑ e ∈ P, x e.1 e.2 :=
    sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => hx.nonneg e.1 e.2
  rw [← sum_div]
  linarith

#print axioms subtour_class_weight

/-- A subtour-feasible point obeys the partition density inequality with factor `1 - 1 / n`. -/
theorem subtour_partition_density {x : V → V → ℝ} (hx : SubtourFeasible x)
    (P : Finset (V × V)) (f : V → V) (h : ∀ e ∉ P, f e.1 = f e.2) :
    (((univ.image f).card - 1 : ℕ) : ℝ) ≤
      ∑ e ∈ P, (1 - 1 / (Fintype.card V : ℝ)) * (x e.1 e.2 / 2) := by
  let Q : Finset V := univ.image f
  have hscale : (0 : ℝ) ≤ 1 - 1 / (Fintype.card V : ℝ) := one_sub_inv_card_nonneg
  by_cases hQ : 2 ≤ Q.card
  · have hsum_P : (Q.card : ℝ) ≤ ∑ e ∈ P, x e.1 e.2 / 2 :=
      subtour_class_weight hx P f h hQ
    have hcard_le : (Q.card : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast (card_le_univ Q)
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := V)
    have hcast : (((Q.card - 1 : ℕ) : ℝ)) = (Q.card : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ Q.card), Nat.cast_one]
    rw [hcast, ← mul_sum]
    calc
      (Q.card : ℝ) - 1 ≤ (1 - 1 / (Fintype.card V : ℝ)) * (Q.card : ℝ) :=
        parts_sub_one_le_scale hn_pos hcard_le
      _ ≤ (1 - 1 / (Fintype.card V : ℝ)) * ∑ e ∈ P, x e.1 e.2 / 2 :=
        mul_le_mul_of_nonneg_left hsum_P hscale
  · have hzero : Q.card - 1 = 0 := by omega
    rw [hzero, Nat.cast_zero]
    exact sum_nonneg fun e _ =>
      mul_nonneg hscale (div_nonneg (hx.nonneg e.1 e.2) (by norm_num))

#print axioms subtour_partition_density

end RailBridge

/-!
# Rank bounds for a real subtour point

Two ordered pairs give two possible copies of one undirected edge.
The test uses the mean number of copies before repairs.
-/

namespace RailBridge
open Finset FractionalCuts TSPRealTours
open scoped Classical

variable {V Ω : Type} [Fintype V] [DecidableEq V] [Nontrivial V] [Fintype Ω]

/-- The expected number of copies in the two directions. -/
noncomputable def pairLoad (p : Ω → ℝ) (S : Ω → Finset (V × V)) (u v : V) : ℝ :=
  Use p S (u, v) + Use p S (v, u)

omit [Nontrivial V] in
private theorem initial_price (p : Ω → ℝ) (S : Ω → Finset (V × V))
    (c : V → V → ℝ) (hs : ∀ i j, c i j = c j i) :
    (∑ e : V × V, Use p S e * c e.1 e.2) = objective c (pairLoad p S) := by
  have hswap : (∑ i, ∑ j, c i j * Use p S (j, i)) =
      ∑ i, ∑ j, c i j * Use p S (i, j) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs j i]
  simp only [objective, Fintype.sum_prod_type, pairLoad, mul_add, sum_add_distrib, hswap]
  rw [show (∑ i, ∑ j, Use p S (i, j) * c i j) = ∑ i, ∑ j, c i j * Use p S (i, j) from
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_comm _ _]
  ring

/-- Double the cost of the repairs and add the cost of the initial edges. -/
theorem pair_partition_tours (r : V) {x : V → V → ℝ}
    (p : Ω → ℝ) (S : Ω → Finset (V × V)) (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (he : ∀ i, EvenState id (S i))
    {t : ℝ} (hpart : PartitionBounds (fun _ => id) S p (fun e => x e.1 e.2 / 2 * t)) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤
        objective c (pairLoad p S) + 2 * t * objective c x := by
  let b := fun e : V × V => x e.1 e.2 / 2 * t
  have hb : ParityBounds id S p (fun e => Use p S e + 2 * b e) := by
    rw [parity_bounds_iff]
    convert hpart using 1
    funext e
    ring
  obtain ⟨A, _, q, l, hq, hq1, hl, hcost⟩ :=
    parity_mixture r PricedForest.connected_id_univ hp hp1 he hb
  refine ⟨A, inferInstance, q, l, hq, hq1, hl, ?_⟩
  intro c hs hz hn htri
  refine (hcost c hs hz hn htri).trans_eq ?_
  simp only [id_eq, add_mul, sum_add_distrib]
  rw [initial_price p S c hs]
  congr 1
  rw [objective, Fintype.sum_prod_type, ← mul_assoc, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by dsimp [b]; ring

#print axioms pair_partition_tours

/-- The mean price includes at most two copies of the repair charge.
The same distribution of tours works for all symmetric metrics. -/
theorem rank_tours (r : V) {x : V → V → ℝ} (hx : SubtourFeasible x)
    (p : Ω → ℝ) (S : Ω → Finset (V × V)) (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (he : ∀ i, EvenState id (S i))
    {t : ℝ} (ht : 0 ≤ t) (hr : RankBound id S p t) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤
        objective c (pairLoad p S) + 2 * t * (1 - 1 / (Fintype.card V : ℝ)) * objective c x := by
  rw [show (2:ℝ) * t * (1 - 1 / (Fintype.card V : ℝ)) =
    2 * (t * (1 - 1 / (Fintype.card V : ℝ))) by ring]
  apply pair_partition_tours r p S hp hp1 he
  apply hr.partition
  intro P f hf
  refine (mul_le_mul_of_nonneg_right (subtour_partition_density hx P f hf) ht).trans_eq ?_
  rw [sum_mul]
  exact sum_congr rfl fun _ _ => by ring

#print axioms rank_tours

end RailBridge

/-!
# Tests at a metric optimum

Only the support and the tight cuts of the optimum limit the initial edge counts.
Each subtour point can use a different set of samples.
-/

namespace RailBridge
open Finset FractionalCuts TSPRealTours
open scoped Classical

variable {V Ω : Type} [Fintype V] [DecidableEq V] [Nontrivial V] [Fintype Ω]

/-- Each tight cut has initial mean weight at most two.
The rank limit is one sixth. -/
theorem rank_optimum (r : V) {x : V → V → ℝ} (hx : SubtourFeasible x)
    (p : Ω → ℝ) (S : Ω → Finset (V × V)) (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (he : ∀ i, EvenState id (S i))
    (hr : RankBound id S p (1/6))
    (hsupp : ∀ i j, x i j = 0 → pairLoad p S i j = 0)
    (htight : ∀ A : Finset V, A.Nonempty → A ≠ univ →
      cutWeight x A = 2 → cutWeight (pairLoad p S) A ≤ 2) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∀ w, SubtourFeasible w → objective c x ≤ objective c w) →
      (∑ i, q i * pathCost c r (l i) r) ≤
        (4 / 3 - 1 / (3 * (Fintype.card V : ℝ))) * objective c x := by
  obtain ⟨A, hA, q, l, hq, hq1, hl, hcost⟩ :=
    rank_tours r hx p S hp hp1 he (by norm_num : (0:ℝ) ≤ 1/6) hr
  refine ⟨A, hA, q, l, hq, hq1, hl, ?_⟩
  intro c hs hz hn htri hmin
  have hpairs := PooledRounding.objective_le_metric_of_tight_cuts (α := 1)
    hx hs htri hmin (y := pairLoad p S) (fun i j => add_comm _ _) hsupp
    (by simpa only [mul_one] using htight)
  refine (hcost c hs hz hn htri).trans ((add_le_add_right hpairs _).trans_eq ?_)
  rw [show (4 / 3 - 1 / (3 * (Fintype.card V : ℝ))) = 1 + 2 * (1/6) * (1 - 1 / (Fintype.card V : ℝ)) by ring]
  ring

#print axioms rank_optimum

end RailBridge
