import ManyPairs.Length

/-!
# Connected even walks on graphs of degrees three and four

For each three-edge cut, require two edges away from any vertex whose deletion preserves both sides.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

private theorem deviation_bounds (a w : ℝ) :
    0 ≤ max (w - a) (4 * (w - a)) - 2 * (w - a) ∧
    a ≤ w + (max (w - a) (4 * (w - a)) - 2 * (w - a)) ∧
    2 * w ≤ 2 * a + (max (w - a) (4 * (w - a)) - 2 * (w - a)) := by
  have h₁ : w - a ≤ max (w - a) (4 * (w - a)) := le_max_left _ _
  have h₂ : 4 * (w - a) ≤ max (w - a) (4 * (w - a)) := le_max_right _ _
  constructor
  · linarith
  constructor <;> linarith

omit [DecidableEq E] in
theorem price_deviation
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hd : ∀ v, (star g v).card ≤ 4)
    (w : E → ℝ) (a : ℝ) :
    ∃ z : E → ℝ, (∀ e, 0 ≤ z e) ∧ (∀ e, a ≤ w e + z e) ∧
      (∀ e, 2 * w e ≤ 2 * a + z e) ∧
      2 * (∑ e, w e) + ((∑ e, z e) + (∑ v, (4 - (star g v).card) : ℕ) * a) =
        4 * Fintype.card V * a + ∑ e, max (w e - a) (4 * (w e - a)) := by
  let z (e : E) := max (w e - a) (4 * (w e - a)) - 2 * (w e - a)
  refine ⟨z,fun e => (deviation_bounds a (w e)).1,fun e => (deviation_bounds a (w e)).2.1,
    fun e => (deviation_bounds a (w e)).2.2,?_⟩
  have ht : 2 * Fintype.card E + (∑ v, (4 - (star g v).card)) = 4 * Fintype.card V := by
    rw [← incidence_total hl,← sum_add_distrib]
    simp [fun v => Nat.add_sub_of_le (hd v),mul_comm]
  have ht' : 2 * (Fintype.card E : ℝ) +
      ((∑ v, (4 - (star g v).card) : ℕ) : ℝ) = 4 * Fintype.card V := by
    exact_mod_cast ht
  unfold z
  rw [sum_sub_distrib,← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  linarith only [congrArg (· * a) ht']

#print axioms price_deviation

/-- An edge below the base price saves its price difference in the estimate.
A price above the base costs four times the difference. -/
theorem subquartic_cost [Nontrivial V] (g : E → V × V)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∀ f, PathSubtour.Nonconstant f → 3 ≤ boundary g f)
    (hd : ∀ v, (star g v).card ≤ 4)
    (h3 : ∀ f, boundary g f = 3 → ∀ v : V,
      (∃ x y, x ≠ v ∧ y ≠ v ∧ f x ≠ f y) →
      2 ≤ ∑ e ∈ univ \ star g v, jump (f (g e).1) (f (g e).2))
    (w : E → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ∃ X F : Finset E, EvenState g X ∧ Connected g (X ∪ F) ∧
      3 * ((∑ e ∈ X, w e) + 2 * ∑ e ∈ F, w e) + 2*a ≤
        4 * Fintype.card V * a + ∑ e, max (w e - a) (4 * (w e - a)) := by
  obtain ⟨z,hz,hlo,hhi,heq⟩ := price_deviation hl hd w a
  rw [← heq]
  have hk : (∑ v, (4 - (star g v).card)) =
      (univ.filter fun v => (star g v).card = 3).card := by
    rw [card_filter]
    exact sum_congr rfl fun u _ => by have := star_lower hc u; split <;> omega
  rw [hk]
  exact mincut_three_cost g hl hc h3 w z ha hz hlo fun e => Or.inl (hhi e)

#print axioms subquartic_cost

/-- The bound is (4n − 2)/3 for unit prices, including nonregular graphs. -/
theorem subquartic_length [Nontrivial V] (g : E → V × V)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∀ f, PathSubtour.Nonconstant f → 3 ≤ boundary g f)
    (hd : ∀ v, (star g v).card ≤ 4)
    (h3 : ∀ f, boundary g f = 3 → ∀ v : V,
      (∃ x y, x ≠ v ∧ y ≠ v ∧ f x ≠ f y) →
      2 ≤ ∑ e ∈ univ \ star g v, jump (f (g e).1) (f (g e).2)) :
    ∃ X F : Finset E, EvenState g X ∧ Connected g (X ∪ F) ∧
      3 * (X.card + 2 * F.card) + 2 ≤ 4 * Fintype.card V := by
  obtain ⟨X,F,he,hh,hw⟩ := subquartic_cost g hl hc hd h3 (fun _ => 1) (a := 1) (by norm_num)
  simp only [sum_const,nsmul_eq_mul,mul_one,sub_self,mul_zero,max_self,add_zero] at hw
  exact ⟨X,F,he,hh,by exact_mod_cast hw⟩

#print axioms subquartic_length

open TSPRealTours FractionalCuts

variable {x c : V → V → ℝ}

/-- The graph can use any edges of the metric. The sum charges only its own edges. -/
theorem subquartic_metric [Nontrivial V] (g : E → V × V)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∀ f, PathSubtour.Nonconstant f → 3 ≤ boundary g f)
    (hd : ∀ v, (star g v).card ≤ 4)
    (h3 : ∀ f, boundary g f = 3 → ∀ v : V,
      (∃ x y, x ≠ v ∧ y ≠ v ∧ f x ≠ f y) →
      2 ≤ ∑ e ∈ univ \ star g v, jump (f (g e).1) (f (g e).2))
    (o : V)
    (cs : ∀ u v, c u v = c v u) (cz : ∀ u, c u u = 0)
    (ct : ∀ u v w, c u w ≤ c u v + c v w) {a : ℝ} (ha : 0 ≤ a) :
    ∃ l, IsTour o l ∧ 3 * pathCost c o l o + 2*a ≤ 4 * Fintype.card V * a +
      ∑ e, max (c (g e).1 (g e).2 - a) (4 * (c (g e).1 (g e).2 - a)) := by
  obtain ⟨X,F,he,hh,hw⟩ := subquartic_cost g hl hc hd h3
    (fun e => c (g e).1 (g e).2) ha
  obtain ⟨l,ht,hp⟩ := parity_completion_tour o he hh
  exact ⟨l,ht,(add_le_add_right (mul_le_mul_of_nonneg_left (hp c cs cz ct)
    (show (0 : ℝ) ≤ 3 by norm_num)) _).trans hw⟩

#print axioms subquartic_metric

/-- The edges of the graph cost at most a. Each positive entry of the subtour
point has price at least a. The point can have arbitrary real entries. -/
theorem cheap_subquartic_tour [Nontrivial V] (g : E → V × V)
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : ∀ f, PathSubtour.Nonconstant f → 3 ≤ boundary g f)
    (hd : ∀ v, (star g v).card ≤ 4)
    (h3 : ∀ f, boundary g f = 3 → ∀ v : V,
      (∃ x y, x ≠ v ∧ y ≠ v ∧ f x ≠ f y) →
      2 ≤ ∑ e ∈ univ \ star g v, jump (f (g e).1) (f (g e).2))
    (o : V)
    (cs : ∀ u v, c u v = c v u) (cz : ∀ u, c u u = 0)
    (ct : ∀ u v w, c u w ≤ c u v + c v w) {a : ℝ} (ha : 0 ≤ a)
    (hcheap : ∀ e, c (g e).1 (g e).2 ≤ a)
    (hx : SubtourFeasible x) (hfloor : ∀ i j, 0 < x i j → a ≤ c i j) :
    ∃ l, IsTour o l ∧ 3 * pathCost c o l o + 2*a +
      (∑ e, (a - c (g e).1 (g e).2)) ≤ 4 * objective c x := by
  obtain ⟨l,ht,hw⟩ := subquartic_metric g hl hc hd h3 o cs cz ct ha
  have he (e : E) : max (c (g e).1 (g e).2 - a) (4 * (c (g e).1 (g e).2 - a)) =
      -(a - c (g e).1 (g e).2) := by
    rw [max_eq_left (by linarith [hcheap e])]
    ring
  simp_rw [he] at hw
  rw [sum_neg_distrib] at hw
  have hcost : (Fintype.card V : ℝ) * a ≤ objective c x := by
    have hr (i : V) : 2*a ≤ ∑ j, c i j * x i j := by
      rw [mul_comm,← hx.row_sum i,mul_sum]
      apply sum_le_sum
      intro j _
      rcases (hx.nonneg i j).eq_or_lt with h|h
      · simp [← h]
      exact mul_le_mul_of_nonneg_right (hfloor _ _ h) h.le
    have hall := sum_le_sum (s := univ) (fun i _ => hr i)
    rw [sum_const,card_univ,nsmul_eq_mul] at hall
    rw [objective]
    linarith
  refine ⟨l,ht,?_⟩
  linarith

#print axioms cheap_subquartic_tour

end
end RailBridge.Paired
