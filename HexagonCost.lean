import HexagonTable

/-!
# Cost of the hexagon point

Each unit edge, heavy edge and light edge occurs two times in the row sums.
-/

namespace Hexagon

open Finset FractionalCuts

private lemma sum_step {V : Type} [Fintype V] (c : City V → City V → ℝ)
    (hc : ∀ u v, c u v = c v u) :
    (∑ p : City V, c p (step p)) =
      2 * ∑ v : V, ∑ i : Slot, c (v, i, true) (v, i + 1, false) := by
  have hrev (v : V) :
      (∑ i : Slot, c (v, i, false) (v, i - 1, true)) =
        ∑ i : Slot, c (v, i, true) (v, i + 1, false) := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : Slot))]
    refine sum_congr rfl fun i _ => ?_
    simp [hc]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, step, Bool.false_eq_true, if_true, if_false]
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_add_distrib, hrev v, two_mul]

private lemma sum_heavy {V : Type} [Fintype V] (c : City V → City V → ℝ)
    (hc : ∀ u v, c u v = c v u) :
    (∑ p : City V, c p (heavy p)) =
      2 * ∑ v : V, ∑ i : Slot, c (v, i, false) (v, i, true) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, heavy, Bool.not_true, Bool.not_false]
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [hc (v, i, true) (v, i, false)]
  ring

private lemma sum_light {V E : Type} [Fintype V] [Fintype E] (w : Wiring V E)
    (c : City V → City V → ℝ) (hc : ∀ u v, c u v = c v u) :
    (∑ p : City V, c p (w.light p)) =
      2 * ∑ e : E, ∑ b : Bool, c (w.tip e false b) (w.tip e true b) := by
  rw [← Equiv.sum_comp w.square]
  simp only [Fintype.sum_prod_type]
  rw [mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool]
  have h1 : ∀ b : Bool, c (w.square (e, true, b)) (w.light (w.square (e, true, b))) =
      c (w.tip e false b) (w.tip e true b) := fun b => by
    change c (w.tip e true b) (w.light (w.tip e true b)) = _
    rw [w.light_tip, Bool.not_true, hc]
  have h2 : ∀ b : Bool, c (w.square (e, false, b)) (w.light (w.square (e, false, b))) =
      c (w.tip e false b) (w.tip e true b) := fun b => by
    change c (w.tip e false b) (w.light (w.tip e false b)) = _
    rw [w.light_tip, Bool.not_false]
  simp_rw [h1, h2]
  ring

theorem Wiring.objective_point {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (w : Wiring V E) (a : ℝ) (c : City V → City V → ℝ) (hc : ∀ u v, c u v = c v u) :
    objective c (w.point a) =
      (∑ t, c (w.link (.inl t)).1 (w.link (.inl t)).2) +
      (1-a) * (∑ t, c (w.link (.inr (.inl t))).1 (w.link (.inr (.inl t))).2) +
      a * ∑ e, ∑ b, c (w.tip e false b) (w.tip e true b) := by
  rw [Wiring.point, FundamentalMatch.objective_table, sum_step c hc, sum_heavy c hc,
    sum_light w c hc]
  simp only [Fintype.sum_prod_type, Wiring.link]
  ring

/-- The objective of the one-third point gives the capacity sum of all edge costs. -/
theorem Wiring.cost {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (w : Wiring V E)
    (k : ℕ) (c : City V → City V → ℝ) (hc : ∀ u v, c u v = c v u) :
    (4 * ((3*k : ℕ) : ℝ)) * objective c (w.point (1/3)) =
      ∑ e, ((k * cap e : ℕ) : ℝ) * c (w.link e).1 (w.link e).2 := by
  rw [w.objective_point _ c hc]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Wiring.link, cap,
    Nat.cast_mul, Nat.cast_ofNat]
  simp_rw [← mul_sum]
  ring

#print axioms Wiring.cost

end Hexagon
