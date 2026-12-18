import ParityBudget

/-!
# Fixed tours from parity budgets

A distribution on even subgraphs with the joint partition bounds gives a single
mixture of tours that works for all metrics.
-/

namespace RailBridge

open Finset TSPRealTours

noncomputable section

variable {I V E : Type} [Fintype I] [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    {g : E → V × V} {S : I → Finset E} {p : I → ℝ} {b : E → ℝ}

omit [Fintype V] [DecidableEq V] in
private theorem cost_bound {J : Type} [Fintype J] (z : J → ℝ) (hz1 : ∑ j, z j = 1)
    (F : J → I → Finset E)
    (hb : ∀ e, Use p S e + 2 * (∑ j, z j * Use p (F j) e) ≤ b e)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    (∑ a : J × I, z a.1 * p a.2 *
      ((∑ e ∈ S a.2, w e) + 2 * ∑ e ∈ F a.1 a.2, w e)) ≤ ∑ e, b e * w e := by
  have hu (j : J) :
      (∑ i, z j * p i * ((∑ e ∈ S i, w e) + 2 * ∑ e ∈ F j i, w e)) =
      ∑ e, z j * ((Use p S e + 2 * Use p (F j) e) * w e) := by
    simp only [← mul_sum, add_mul, mul_assoc, sum_add_distrib, use_price]
    congr 1
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [Fintype.sum_prod_type]
  simp_rw [hu]
  rw [sum_comm]
  refine sum_le_sum fun e _ => ?_
  calc
    _ = (Use p S e + 2 * (∑ j, z j * Use p (F j) e)) * w e := by
      simp only [← mul_assoc, ← sum_mul, mul_add, sum_add_distrib, hz1, one_mul]
      rw [mul_sum]
      congr 2
      exact sum_congr rfl fun j _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hb e) (hw e)

variable [Nontrivial V]

theorem parity_mixture (r : V) (hall : Connected g univ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (he : ∀ i, EvenState g (S i)) (hb : ParityBounds g S p b) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ a, 0 ≤ q a) ∧ (∑ a, q a = 1) ∧ (∀ a, IsTour r (l a)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ a, q a * pathCost c r (l a) r) ≤ ∑ e, b e * c (g e).1 (g e).2 := by
  obtain ⟨J, hJ, z, F, hz, hz1, hc, hcost⟩ := (parity_bounds_completion hall hp).mp hb
  choose l ht hle using fun a : J × I => parity_completion_tour r (he a.2) (hc a.1 a.2)
  let q := fun a : J × I => z a.1 * p a.2
  have hq (a : J × I) : 0 ≤ q a := mul_nonneg (hz _) (hp _)
  refine ⟨J × I, inferInstance, q, l, hq, ?_, ht, ?_⟩
  · simp only [q, Fintype.sum_prod_type, ← mul_sum, hp1, mul_one, hz1]
  intro c hsym hd hn htri
  exact le_trans
    (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hle a c hsym hd htri) (hq a))
    (cost_bound z hz1 F hcost (fun e => c (g e).1 (g e).2) (fun _ => hn _ _))

theorem parity_tour_bound (r : V) (hall : Connected g univ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (he : ∀ i, EvenState g (S i)) (hb : ParityBounds g S p b)
    (c : V → V → ℝ) (hsym : ∀ i j, c i j = c j i) (hd : ∀ i, c i i = 0)
    (hn : ∀ i j, 0 ≤ c i j) (htri : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ ∑ e, b e * c (g e).1 (g e).2 := by
  obtain ⟨A, hA, q, l, hq, hq1, ht, hle⟩ := parity_mixture r hall hp hp1 he hb
  have hne : (univ : Finset A).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at hq1
    exact zero_ne_one hq1
  obtain ⟨a, _, ha⟩ := exists_min_image _ (fun i => pathCost c r (l i) r) hne
  refine ⟨l a, ht a, ?_⟩
  calc
    _ = ∑ i, q i * pathCost c r (l a) r := by rw [← sum_mul, hq1, one_mul]
    _ ≤ _ := le_trans
      (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (ha i hi) (hq i))
      (hle c hsym hd hn htri)

#print axioms parity_mixture
#print axioms parity_tour_bound

end
end RailBridge
