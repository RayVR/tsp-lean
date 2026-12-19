import PrismBase
import Mathlib.Data.Fintype.BigOperators

/-!
# Ring data for subtour points with unit rungs

This file proves flow balance and an objective formula for symmetric subtour points on `City n`.
The results apply to points with unit rungs and support on adjacent columns.
The point `x n 1` satisfies the rung and support conditions.
-/

open scoped BigOperators

namespace PrismBarrier

/-- Transition weight from `(i, a)` to `(i + 1, !t)`. -/
noncomputable def transition {n : ℕ} [NeZero n]
    (z : City n → City n → ℝ) (i : Fin n) (a t : Bool) : ℝ :=
  z (i, a) (i + 1, !t)

variable {n : ℕ} [NeZero n]

private lemma fin_sum_three_neighbors (hn : 3 ≤ n) (i : Fin n) (g : Fin n → ℝ)
    (hg : ∀ j, i ≠ j → i + 1 ≠ j → j + 1 ≠ i → g j = 0) :
    ∑ j : Fin n, g j = g i + g (i + 1) + g (i - 1) := by
  let S : Finset (Fin n) := {i, i + 1, i - 1}
  have hsub : ∑ j : Fin n, g j = ∑ j ∈ S, g j := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_
    have h1 : i ≠ j := fun h => hj (by simp [S, h])
    have h2 : i + 1 ≠ j := fun h => hj (by simp [S, h])
    have h3 : j + 1 ≠ i := by
      intro h
      apply hj
      have hj_eq : j = i - 1 := by
        rw [← h, add_sub_cancel_right]
      simp [S, hj_eq]
    exact hg j h1 h2 h3
  have hne1 : i ≠ i + 1 := (add_one_ne_self hn i).symm
  have hne2 : i ≠ i - 1 := by
    intro h
    have h' : i + 1 = i - 1 + 1 := congrArg (· + 1) h
    rw [sub_add_cancel] at h'
    exact add_one_ne_self hn i h'
  have hne3 : i + 1 ≠ i - 1 := add_one_ne_sub_one hn i
  rw [hsub]
  simp only [S]
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · ring
  · simp [hne3]
  · simp [hne1, hne2]

private lemma bool_sum_split (f : Bool → ℝ) (t : Bool) :
    ∑ b : Bool, f b = f t + f (!t) := by
  cases t <;> simp [Fintype.sum_bool, add_comm]

private lemma bool_sum_not (f : Bool → ℝ) :
    ∑ b : Bool, f (!b) = ∑ b : Bool, f b := by
  simp [Fintype.sum_bool, add_comm]

/-- Flow balance between adjacent column bundles for a subtour point with unit rungs. -/
theorem ring_flow_balance (hn : 3 ≤ n) {z : City n → City n → ℝ}
    (hz : FractionalCuts.SubtourFeasible z)
    (hr : ∀ i, z (i, false) (i, true) = 1)
    (hs : ∀ i j a t, i ≠ j → i + 1 ≠ j → j + 1 ≠ i → z (i, a) (j, t) = 0)
    (hunit : ∀ i, ∑ a, ∑ t, transition z i a t = 1) :
    ∀ i t, (∑ a, transition z i a t) = ∑ a, transition z (i + 1) t a := by
  intro i t
  have hrow : ∑ w : City n, z (i + 1, !t) w = 2 := hz.row_sum (i + 1, !t)
  rw [Fintype.sum_prod_type] at hrow
  have hthree :
      (∑ j : Fin n, ∑ b : Bool, z (i + 1, !t) (j, b)) =
        (∑ b : Bool, z (i + 1, !t) (i + 1, b)) +
          (∑ b : Bool, z (i + 1, !t) (i + 1 + 1, b)) +
          (∑ b : Bool, z (i + 1, !t) (i + 1 - 1, b)) := by
    refine fin_sum_three_neighbors hn (i + 1) (fun j => ∑ b : Bool, z (i + 1, !t) (j, b)) ?_
    intro j h1 h2 h3
    exact Finset.sum_eq_zero fun b _ => hs (i + 1) j (!t) b h1 h2 h3
  have hrung : (∑ b : Bool, z (i + 1, !t) (i + 1, b)) = 1 := by
    rw [bool_sum_split _ t, hz.diag_zero (i + 1, !t), add_zero]
    cases t
    · rw [hz.symm]
      exact hr (i + 1)
    · exact hr (i + 1)
  have hright :
      (∑ b : Bool, z (i + 1, !t) (i + 1 + 1, b)) = ∑ a : Bool, transition z (i + 1) (!t) a := by
    rw [← bool_sum_not (fun b => z (i + 1, !t) (i + 1 + 1, b))]
    rfl
  have hleft :
      (∑ b : Bool, z (i + 1, !t) (i + 1 - 1, b)) = ∑ a : Bool, transition z i a t := by
    rw [add_sub_cancel_right]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact hz.symm (i + 1, !t) (i, a)
  have hdeg : (∑ a : Bool, transition z i a t) + (∑ a : Bool, transition z (i + 1) (!t) a) = 1 := by
    linarith
  have hbundle :
      (∑ a : Bool, transition z (i + 1) t a) + (∑ a : Bool, transition z (i + 1) (!t) a) = 1 := by
    have hu := hunit (i + 1)
    rwa [bool_sum_split (fun b => ∑ a : Bool, transition z (i + 1) b a) t] at hu
  linarith

/-- Objective formula in terms of transition weights and rung weights. -/
theorem ring_objective (hn : 3 ≤ n) {z c : City n → City n → ℝ}
    (hz : FractionalCuts.SubtourFeasible z)
    (hs : ∀ i j a t, i ≠ j → i + 1 ≠ j → j + 1 ≠ i → z (i, a) (j, t) = 0)
    (hc : ∀ u v, c u v = c v u) :
    FractionalCuts.objective c z =
      (∑ i, ∑ a, ∑ t, transition z i a t * c (i, a) (i + 1, !t)) +
        ∑ i, z (i, false) (i, true) * c (i, false) (i, true) := by
  unfold FractionalCuts.objective
  have hsplit :
      (∑ u : City n, ∑ v : City n, c u v * z u v) =
        (∑ i : Fin n, ∑ a : Bool, ∑ b : Bool, c (i, a) (i, b) * z (i, a) (i, b)) +
          (∑ i : Fin n, ∑ a : Bool, ∑ b : Bool, c (i, a) (i + 1, b) * z (i, a) (i + 1, b)) +
          (∑ i : Fin n, ∑ a : Bool, ∑ b : Bool, c (i, a) (i - 1, b) * z (i, a) (i - 1, b)) := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ i : Fin n, ∀ a : Bool,
        (∑ v : City n, c (i, a) v * z (i, a) v) =
          (∑ b : Bool, c (i, a) (i, b) * z (i, a) (i, b)) +
            (∑ b : Bool, c (i, a) (i + 1, b) * z (i, a) (i + 1, b)) +
            (∑ b : Bool, c (i, a) (i - 1, b) * z (i, a) (i - 1, b)) := by
      intro i a
      rw [Fintype.sum_prod_type]
      refine fin_sum_three_neighbors hn i
        (fun j => ∑ b : Bool, c (i, a) (j, b) * z (i, a) (j, b)) ?_
      intro j h1 h2 h3
      exact Finset.sum_eq_zero fun b _ => by
        rw [hs i j a b h1 h2 h3, mul_zero]
    simp_rw [hinner, Finset.sum_add_distrib]
  have hsame :
      (∑ i : Fin n, ∑ a : Bool, ∑ b : Bool, c (i, a) (i, b) * z (i, a) (i, b)) =
        2 * ∑ i : Fin n, z (i, false) (i, true) * c (i, false) (i, true) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fintype.sum_bool, hz.diag_zero, mul_zero, add_zero, zero_add]
    rw [hc (i, true) (i, false), hz.symm (i, true) (i, false)]
    ring
  have hfwd :
      (∑ i : Fin n, ∑ a : Bool, ∑ b : Bool, c (i, a) (i + 1, b) * z (i, a) (i + 1, b)) =
        ∑ i : Fin n, ∑ a : Bool, ∑ t : Bool, transition z i a t * c (i, a) (i + 1, !t) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    rw [← bool_sum_not (fun b => c (i, a) (i + 1, b) * z (i, a) (i + 1, b))]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold transition
    ring
  have hbwd :
      (∑ i : Fin n, ∑ a : Bool, ∑ b : Bool, c (i, a) (i - 1, b) * z (i, a) (i - 1, b)) =
        ∑ i : Fin n, ∑ a : Bool, ∑ t : Bool, transition z i a t * c (i, a) (i + 1, !t) := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin n))]
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    rw [← hfwd]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    rw [hc (i + 1, a) (i, b), hz.symm (i + 1, a) (i, b)]
  rw [hsplit, hsame, hfwd, hbwd]
  ring

/-- Each rung of `x n 1` has weight `1`. -/
theorem x_one_rung (i : Fin n) : x n 1 (i, false) (i, true) = 1 := by
  unfold x
  simp

/-- Edges of `x n 1` outside the same or adjacent columns have weight `0`. -/
theorem x_one_support (i j : Fin n) (a t : Bool)
    (hij : i ≠ j) (hi1 : i + 1 ≠ j) (hj1 : j + 1 ≠ i) :
    x n 1 (i, a) (j, t) = 0 := by
  refine x_zero 1 (i, a) (j, t) ?_
  unfold adj
  rintro (⟨h1, _⟩ | ⟨_, h2 | h2⟩)
  · exact hij h1
  · exact hi1 h2
  · exact hj1 h2

#print axioms ring_flow_balance
#print axioms ring_objective
#print axioms x_one_rung
#print axioms x_one_support

end PrismBarrier
