import JoinPrice
import GraphRepresentation

/-!
# Select a vertex star by weight

Each edge without a loop has two different end vertices.
The sum of all star weights is equal to two times the total weight of all edges.
Thus the maximum star weight is equal to or more than the mean.
-/

namespace RailBridge.TwoPort
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Nontrivial V] [Fintype E]
    {g : E → V × V}

omit [Nontrivial V] in
private lemma sum_star_weights (hl : ∀ e, (g e).1 ≠ (g e).2) (w : E → ℝ) :
    ∑ v : V, ∑ e : E, (if decide ((g e).1 = v) ≠ decide ((g e).2 = v) then w e else 0) =
      2 * ∑ e : E, w e := by
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  have hpoint : ∀ v : V,
      (if decide ((g e).1 = v) ≠ decide ((g e).2 = v) then w e else 0) =
        (if (g e).1 = v then w e else 0) + (if (g e).2 = v then w e else 0) := by
    intro v
    by_cases h1 : (g e).1 = v <;> by_cases h2 : (g e).2 = v
    · exact ((hl e) (h1.trans h2.symm)).elim
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  simp_rw [hpoint, sum_add_distrib]
  simp [two_mul]

/-- The maximum star weight bounds the mean. -/
theorem select_star (hl : ∀ e, (g e).1 ≠ (g e).2)
    (w : E → ℝ) :
    ∃ v : V, 2 * (∑ e, w e) ≤ (Fintype.card V : ℝ) *
      ∑ e, if decide ((g e).1 = v) ≠ decide ((g e).2 = v) then w e else 0 := by
  let f : V → ℝ := fun v =>
    ∑ e : E, if decide ((g e).1 = v) ≠ decide ((g e).2 = v) then w e else 0
  obtain ⟨v, _, hv⟩ := exists_max_image univ f univ_nonempty
  refine ⟨v, ?_⟩
  calc
    2 * ∑ e, w e = ∑ u : V, f u := (sum_star_weights hl w).symm
    _ ≤ ∑ _u : V, f v := sum_le_sum fun u _ => hv u (mem_univ u)
    _ = (Fintype.card V : ℝ) * f v := by simp [sum_const, nsmul_eq_mul]

#print axioms select_star

end RailBridge.TwoPort

/-!
# Tours from a constant star budget

A constant connector budget gives one tour mixture for all symmetric metrics.
A positive saving gives a cost ratio less than `4 / 3`.
-/

namespace RailBridge.TwoPort

open Finset TSPRealTours FractionalCuts

variable {V E : Type} [Fintype V] [DecidableEq V] [Nontrivial V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

/-- The uniform budget has a saving of `saving/(6n)` for each edge. -/
theorem star_tours (saving : ℝ) (r : V) (he : EvenState g univ)
    (hp : ∀ w : E → ℝ, (∀ e, 0 ≤ w e) →
      ∃ s H : Finset E, EvenState g s ∧ Connected g (s ∪ H) ∧ Connected g (sᶜ ∪ H) ∧
        6 * (Fintype.card V : ℝ) * (∑ e ∈ H, w e) ≤
          ((Fintype.card V : ℝ) - saving) * ∑ e, w e) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤
        (4 / 3 - saving / (3 * (Fintype.card V : ℝ))) * objective c (graphPoint 4 g) := by
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hall : Connected g univ := by
    obtain ⟨s, H, _, hc, _, _⟩ := hp (fun _ => 0) (fun _ => le_rfl)
    exact connected_mono hc (subset_univ _)
  let b : E → ℝ := fun _ => ((Fintype.card V : ℝ) - saving) / (6 * (Fintype.card V : ℝ))
  have hprice : ∀ w : E → ℝ, (∀ e, 0 ≤ w e) →
      ∃ s H : Finset E, EvenState g s ∧ Connected g (s ∪ H) ∧ Connected g (sᶜ ∪ H) ∧
        (∑ e ∈ H, w e) ≤ ∑ e, b e * w e := by
    intro w hw
    obtain ⟨s, H, hs, hc1, hc2, hle⟩ := hp w hw
    refine ⟨s, H, hs, hc1, hc2, ?_⟩
    rw [← mul_sum]
    have h6n : (0 : ℝ) < 6 * (Fintype.card V : ℝ) := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀' h6n]
    exact hle
  obtain ⟨A, _, q, l, hq, hq1, hl, hcost⟩ := complementary_tours r hall he hprice
  refine ⟨A, inferInstance, q, l, hq, hq1, hl, ?_⟩
  intro c cs cz cn ct
  refine (hcost c cs cz cn ct).trans_eq ?_
  rw [graphPoint_cost 4 g c cs]
  dsimp only [b]
  rw [← mul_sum]
  have hne : (Fintype.card V : ℝ) ≠ 0 := hn.ne'
  push_cast
  field_simp [hne]
  ring

#print axioms star_tours

end RailBridge.TwoPort

/-!
# A half-integral metric bound from two price inequalities

Select a vertex with maximum total price on its incident edges.
For `n` vertices, the remaining repair allowance is at most `(n-2)/(6n)` for each edge.
One distribution of tours has the resulting bound for all symmetric metrics.
-/

namespace RailBridge.TwoPort
open Finset TSPRealTours FractionalCuts

variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]

omit [Nontrivial V] in
theorem half_graph {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = (m : ℝ)) :
    ∃ (E : Type) (_ : Fintype E) (g : E → V × V),
      (∀ e, (g e).1 ≠ (g e).2) ∧
      (∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 4 * ∑ v, q v) ∧
      (∀ f, PathSubtour.Nonconstant f → 4 ≤ boundary g f) ∧ x = graphPoint 4 g := by
  apply graph_representation hx 4 (by decide)
  intro i j
  obtain ⟨m, hm⟩ := hh i j
  exact ⟨m, by push_cast; linarith⟩

/-- It suffices to check the two inequalities on smaller shores with distinct ports and minimum internal cut three. -/
theorem half_integral_tours (hb : UnsplitRules (Fintype.card V)) {x : V → V → ℝ}
    (hx : SubtourFeasible x) (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = (m : ℝ)) (r : V) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤
        (4 / 3 - 2 / (3 * (Fintype.card V : ℝ))) * objective c x := by
  classical
  obtain ⟨E, _, g, hl, hr, hc, rfl⟩ := half_graph hx hh
  have hs := single_boundary hl hr
  have hcut (v : V) := cut_price hb hl hs hc (hs v (fun u => decide (u = v)) (by simp))
  apply star_tours 2 r (hcut r).1
  intro w hw
  obtain ⟨v, hv⟩ := select_star hl w
  obtain ⟨s, H, he, hred, hblue, hp⟩ := (hcut v).2 w hw
  refine ⟨s, H, he, hred, hblue, ?_⟩
  have hn : 0 ≤ (Fintype.card V : ℝ) := by positivity
  linarith only [mul_le_mul_of_nonneg_left hp hn, hv]

#print axioms half_integral_tours

end RailBridge.TwoPort
