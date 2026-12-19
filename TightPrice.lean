import FractionalCuts

/-!
# Objective limits from tight cuts

A primal perturbation gives a maximum limit on `objective c y` from the tight cuts of `x`.
If `x` has the minimum objective in the cut relaxation, a limit on each tight cut gives the same
limit on `objective c y`.
A weighted sum of signed symmetric matrices has the same limit.
-/

namespace TightPrice

open Finset FractionalCuts
open scoped BigOperators

section Helpers

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma cutWeight_perturb (x y : V → V → ℝ) (α t : ℝ) (A : Finset V) :
    cutWeight (fun i j => ((t + α) * x i j - y i j) / t) A =
      ((t + α) * cutWeight x A - cutWeight y A) / t := by
  unfold cutWeight crossWeight
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]

omit [DecidableEq V] in
private lemma objective_perturb (c x y : V → V → ℝ) (α t : ℝ) :
    objective c (fun i j => ((t + α) * x i j - y i j) / t) =
      ((t + α) * objective c x - objective c y) / t := by
  unfold objective
  have hterm : ∀ i j : V,
      c i j * (((t + α) * x i j - y i j) / t) =
        ((t + α) * (c i j * x i j) - c i j * y i j) * t⁻¹ := by
    intro i j
    ring
  simp_rw [hterm, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private lemma cutWeight_weighted {I : Type*} [Fintype I]
    (μ : I → ℝ) (y : I → V → V → ℝ) (A : Finset V) :
    cutWeight (fun i j => ∑ k : I, μ k * y k i j) A =
      ∑ k : I, μ k * cutWeight (y k) A := by
  unfold cutWeight crossWeight
  calc
    (∑ u ∈ A, ∑ v ∈ Aᶜ, ∑ k : I, μ k * y k u v)
        = ∑ u ∈ A, ∑ k : I, ∑ v ∈ Aᶜ, μ k * y k u v := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
    _ = ∑ k : I, ∑ u ∈ A, ∑ v ∈ Aᶜ, μ k * y k u v := Finset.sum_comm
    _ = ∑ k : I, μ k * ∑ u ∈ A, ∑ v ∈ Aᶜ, y k u v := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp_rw [← Finset.mul_sum]

omit [DecidableEq V] in
private lemma objective_weighted {I : Type*} [Fintype I]
    (c : V → V → ℝ) (μ : I → ℝ) (y : I → V → V → ℝ) :
    objective c (fun i j => ∑ k : I, μ k * y k i j) =
      ∑ k : I, μ k * objective c (y k) := by
  unfold objective
  calc
    (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, c u v * ∑ k : I, μ k * y k u v
        = (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, ∑ k : I, μ k * (c u v * y k u v) := by
      congr 1
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    _ = (1 / 2 : ℝ) * ∑ u : V, ∑ k : I, ∑ v : V, μ k * (c u v * y k u v) := by
      congr 1
      refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = (1 / 2 : ℝ) * ∑ k : I, ∑ u : V, ∑ v : V, μ k * (c u v * y k u v) := by
      congr 1
      exact Finset.sum_comm
    _ = ∑ k : I, μ k * ((1 / 2 : ℝ) * ∑ u : V, ∑ v : V, c u v * y k u v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp_rw [← Finset.mul_sum]
      ring

end Helpers

/-- If `x` has the minimum objective in the cut relaxation, a limit `2 * α` on each tight cut
of `x` gives `objective c y ≤ α * objective c x`. -/
theorem objective_le_of_tight_cuts {V : Type*} [Fintype V] [DecidableEq V]
    {x y c : V → V → ℝ} {α : ℝ}
    (hx : SubtourFeasible x)
    (hmin : ∀ w : V → V → ℝ,
      (∀ i j, w i j = w j i) →
      (∀ i, w i i = 0) →
      (∀ i j, 0 ≤ w i j) →
      (∀ A : Finset V, A.Nonempty → A ≠ univ → 2 ≤ cutWeight w A) →
      objective c x ≤ objective c w)
    (hysymm : ∀ i j, y i j = y j i)
    (hsupp : ∀ i j, x i j = 0 → y i j = 0)
    (htight : ∀ A : Finset V, A.Nonempty → A ≠ univ →
      cutWeight x A = 2 → cutWeight y A ≤ 2 * α) :
    objective c y ≤ α * objective c x := by
  let edgeBound : ℝ := ∑ i : V, ∑ j : V, max 0 (y i j / x i j - α)
  let cutBound : ℝ :=
    ∑ A : Finset V, max 0 ((cutWeight y A - α * cutWeight x A) / (cutWeight x A - 2))
  let t : ℝ := 1 + edgeBound + cutBound
  have hedge_nonneg : 0 ≤ edgeBound :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hcut_nonneg : 0 ≤ cutBound :=
    Finset.sum_nonneg fun _ _ => le_max_left _ _
  have ht_pos : 0 < t := by
    dsimp only [t]
    linarith
  have ht_edge : ∀ i j : V, y i j / x i j - α ≤ t := by
    intro i j
    have h1 : y i j / x i j - α ≤ max 0 (y i j / x i j - α) := le_max_right _ _
    have h2 : max 0 (y i j / x i j - α) ≤ ∑ j' : V, max 0 (y i j' / x i j' - α) :=
      Finset.single_le_sum (f := fun j' => max 0 (y i j' / x i j' - α))
        (fun _ _ => le_max_left _ _) (Finset.mem_univ j)
    have h3 : (∑ j' : V, max 0 (y i j' / x i j' - α)) ≤ edgeBound :=
      Finset.single_le_sum (f := fun i' => ∑ j' : V, max 0 (y i' j' / x i' j' - α))
        (fun _ _ => Finset.sum_nonneg fun _ _ => le_max_left _ _)
        (Finset.mem_univ i)
    dsimp only [t]
    linarith
  have ht_cut : ∀ A : Finset V,
      (cutWeight y A - α * cutWeight x A) / (cutWeight x A - 2) ≤ t := by
    intro A
    have h1 : (cutWeight y A - α * cutWeight x A) / (cutWeight x A - 2) ≤
        max 0 ((cutWeight y A - α * cutWeight x A) / (cutWeight x A - 2)) :=
      le_max_right _ _
    have h2 : max 0 ((cutWeight y A - α * cutWeight x A) / (cutWeight x A - 2)) ≤ cutBound :=
      Finset.single_le_sum
        (f := fun B => max 0 ((cutWeight y B - α * cutWeight x B) / (cutWeight x B - 2)))
        (fun _ _ => le_max_left _ _) (Finset.mem_univ A)
    dsimp only [t]
    linarith
  let w : V → V → ℝ := fun i j => ((t + α) * x i j - y i j) / t
  have hw_symm : ∀ i j, w i j = w j i := by
    intro i j
    dsimp only [w]
    rw [hx.symm i j, hysymm i j]
  have hw_diag : ∀ i, w i i = 0 := by
    intro i
    have hxi : x i i = 0 := hx.diag_zero i
    have hyi : y i i = 0 := hsupp i i hxi
    simp [w, hxi, hyi]
  have hw_nonneg : ∀ i j, 0 ≤ w i j := by
    intro i j
    by_cases hx0 : x i j = 0
    · have hy0 : y i j = 0 := hsupp i j hx0
      simp [w, hx0, hy0]
    · have hxpos : 0 < x i j := lt_of_le_of_ne (hx.nonneg i j) (Ne.symm hx0)
      have hbound : y i j / x i j ≤ t + α := by linarith [ht_edge i j]
      have hnum : y i j ≤ (t + α) * x i j := (div_le_iff₀ hxpos).mp hbound
      exact div_nonneg (sub_nonneg.mpr hnum) ht_pos.le
  have hw_cut : ∀ A : Finset V, A.Nonempty → A ≠ univ → 2 ≤ cutWeight w A := by
    intro A hAne hAuniv
    dsimp only [w]
    rw [cutWeight_perturb, le_div_iff₀ ht_pos]
    by_cases hAeq : cutWeight x A = 2
    · have hyA : cutWeight y A ≤ 2 * α := htight A hAne hAuniv hAeq
      rw [hAeq]
      linarith
    · have hAge : 2 ≤ cutWeight x A := hx.subtour A hAne hAuniv
      have hAgt : 0 < cutWeight x A - 2 := sub_pos.mpr (lt_of_le_of_ne hAge (Ne.symm hAeq))
      have hmul : cutWeight y A - α * cutWeight x A ≤ t * (cutWeight x A - 2) :=
        (div_le_iff₀ hAgt).mp (ht_cut A)
      linarith
  have hle : objective c x ≤ objective c w := hmin w hw_symm hw_diag hw_nonneg hw_cut
  dsimp only [w] at hle
  rw [objective_perturb, le_div_iff₀ ht_pos] at hle
  linarith

/-- A limit `2 * α` on the weighted cut sum of each tight cut of `x` gives the same limit on
the weighted objective sum. -/
theorem weighted_objective_le_of_tight_cuts {V : Type*} [Fintype V] [DecidableEq V]
    {I : Type*} [Fintype I]
    {x c : V → V → ℝ} {μ : I → ℝ} {y : I → V → V → ℝ} {α : ℝ}
    (hx : SubtourFeasible x)
    (hmin : ∀ w : V → V → ℝ,
      (∀ i j, w i j = w j i) →
      (∀ i, w i i = 0) →
      (∀ i j, 0 ≤ w i j) →
      (∀ A : Finset V, A.Nonempty → A ≠ univ → 2 ≤ cutWeight w A) →
      objective c x ≤ objective c w)
    (hysymm : ∀ k i j, y k i j = y k j i)
    (hsupp : ∀ k i j, x i j = 0 → y k i j = 0)
    (htight : ∀ A : Finset V, A.Nonempty → A ≠ univ →
      cutWeight x A = 2 → (∑ k : I, μ k * cutWeight (y k) A) ≤ 2 * α) :
    (∑ k : I, μ k * objective c (y k)) ≤ α * objective c x := by
  let Y : V → V → ℝ := fun i j => ∑ k : I, μ k * y k i j
  have hYsymm : ∀ i j, Y i j = Y j i := by
    intro i j
    dsimp only [Y]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hysymm k i j]
  have hYsupp : ∀ i j, x i j = 0 → Y i j = 0 := by
    intro i j hx0
    dsimp only [Y]
    exact Finset.sum_eq_zero fun k _ => by rw [hsupp k i j hx0, mul_zero]
  have hYtight : ∀ A : Finset V, A.Nonempty → A ≠ univ →
      cutWeight x A = 2 → cutWeight Y A ≤ 2 * α := by
    intro A hAne hAuniv hAeq
    dsimp only [Y]
    rw [cutWeight_weighted]
    exact htight A hAne hAuniv hAeq
  have hbound : objective c Y ≤ α * objective c x :=
    objective_le_of_tight_cuts hx hmin hYsymm hYsupp hYtight
  dsimp only [Y] at hbound
  rwa [objective_weighted] at hbound

#print axioms objective_le_of_tight_cuts
#print axioms weighted_objective_le_of_tight_cuts

end TightPrice
