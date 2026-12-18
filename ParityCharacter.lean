import ParityMixture
import ParityCompression
import FractionalCuts

/-!
# A metric tour bound from the parity of edge subsets

Even subgraphs can be disconnected. A common edge budget must cover the
expected number of selected edges and the cost of a double completion.
The other implication uses shortest paths with nonnegative edge prices.
-/

namespace RailBridge

open Finset TSPRealTours

noncomputable section

variable {I V E : Type} [Fintype I] [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    {g : E → V × V} {S : I → Finset E} {p : I → ℝ} {b : E → ℝ}

/-- Test all symmetric metrics with one fixed table of edge budgets. -/
def TourBudget {V E : Type} [Fintype V] [Fintype E]
    (g : E → V × V) (r : V) (b : E → ℝ) : Prop :=
  ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
    (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ ∑ e, b e * c (g e).1 (g e).2

/-- Apply a metric tour bound to arbitrary edge prices. Keep the selected
edges and one completion, with the cost of each repair edge counted two times. -/
theorem priced_parity (r : V) (hall : Connected g univ) (hb : ∀ e, 0 ≤ b e)
    (ht : TourBudget g r b)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ s F, EvenState g s ∧ Connected g (s ∪ F) ∧
      (∑ e ∈ s, w e) + 2 * (∑ e ∈ F, w e) ≤ ∑ e, b e * w e := by
  obtain ⟨c, hs, hd, hn, htri, hedge, hc⟩ := parity_compression g hall r w hw
  obtain ⟨l, hl, hle⟩ := ht c hs hd hn htri
  obtain ⟨s, f, he, hconn, hu⟩ := hc l hl
  exact ⟨s, f, he, hconn, hu.trans (hle.trans
    (sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hedge e) (hb e)))⟩

variable [Nontrivial V]

/-- The metric bound is equivalent to a distribution on even subgraphs.
The distribution must satisfy the joint partition inequalities. -/
theorem metric_iff_parity (r : V) (hall : Connected g univ) (hb : ∀ e, 0 ≤ b e) :
    (∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      ∃ l, IsTour r l ∧ pathCost c r l r ≤ ∑ e, b e * c (g e).1 (g e).2) ↔
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (T : A → Finset E),
      (∀ a, 0 ≤ q a) ∧ (∑ a, q a = 1) ∧ (∀ a, EvenState g (T a)) ∧ ParityBounds g T q b := by
  classical
  constructor
  · intro ht
    let A := {a : Finset E × Finset E // EvenState g a.1 ∧ Connected g (a.1 ∪ a.2)}
    let T := fun a : A => a.val.1
    let F := fun a : A => a.val.2
    let L := fun (a : A) e => (if e ∈ T a then (1 : ℝ) else 0) +
      2 * (if e ∈ F a then (1 : ℝ) else 0)
    have hload (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
        ∃ a, ∑ e, L a e * w e ≤ ∑ e, b e * w e := by
      obtain ⟨s, f, he, hconn, hu⟩ := priced_parity r hall hb ht w hw
      let a : A := ⟨(s, f), he, hconn⟩
      refine ⟨a, ?_⟩
      calc
        _ = (∑ e ∈ s, w e) + 2 * ∑ e ∈ f, w e := by
          simp only [L, add_mul, mul_assoc, ite_mul, one_mul, zero_mul, sum_add_distrib,
            ← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_sum]
          rfl
        _ ≤ _ := hu
    obtain ⟨q, hq, hq1, hL⟩ := load_distribution L hload
    refine ⟨A, inferInstance, q, T, hq, hq1, fun a => a.property.1, ?_⟩
    apply (parity_bounds_completion hall hq).mpr
    refine ⟨Unit, inferInstance, fun _ => 1, fun _ => F, fun _ => zero_le_one,
      by simp, fun _ a => a.property.2, ?_⟩
    intro e
    simp only [Fintype.sum_unique, one_mul, Use]
    rw [mul_sum, ← sum_add_distrib]
    refine le_trans (le_of_eq (sum_congr rfl fun a _ => ?_)) (hL e)
    by_cases he : e ∈ F a <;> simp [L, he, mul_add, mul_ite]
    ring
  · rintro ⟨A, _, q, T, hq, hq1, he, hp⟩
    exact parity_tour_bound r hall hq hq1 he hp

open FractionalCuts in
/-- Apply the criterion to a subtour point. The two orders of a pair give parallel edges. -/
theorem four_thirds_iff_parity (r : V) {x : V → V → ℝ} (hx : SubtourFeasible x) :
    (∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4 / 3 * objective c x) ↔
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (T : A → Finset (V × V)),
      (∀ a, 0 ≤ q a) ∧ (∑ a, q a = 1) ∧ (∀ a, EvenState id (T a)) ∧
      ParityBounds id T q (fun e => 2 / 3 * x e.1 e.2) := by
  have hall : Connected (id : V × V → V × V) univ := fun f hf i j => hf (i, j) (mem_univ _)
  have hb (e : V × V) : 0 ≤ 2 / 3 * x e.1 e.2 := mul_nonneg (by norm_num) (hx.nonneg _ _)
  have heq (c : V → V → ℝ) : 4 / 3 * objective c x =
      ∑ e : V × V, 2 / 3 * x e.1 e.2 * c (id e).1 (id e).2 := by
    rw [objective, Fintype.sum_prod_type, ← mul_assoc, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by simp only [id]; ring
  simp_rw [heq]
  exact metric_iff_parity r hall hb

#print axioms metric_iff_parity
#print axioms four_thirds_iff_parity

end
end RailBridge
