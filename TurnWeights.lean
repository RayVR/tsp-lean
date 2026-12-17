import CutObjectives
import Mathlib.Tactic

/-!
# Fractional shortcuts through independent vertices

The weight T v a b pairs the edge from v to a with the edge from v to b.
The two orders of a pair have the same weight. The cut weight decreases
by their sum if v and the two endpoints are on opposite sides.
-/

namespace FractionalCuts
open Finset CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Indicator that the center and the two endpoints are on opposite sides. -/
def turn (S : Finset V) (v a b : V) : ℝ :=
  if (v ∉ S ∧ a ∈ S ∧ b ∈ S) ∨ (v ∈ S ∧ a ∉ S ∧ b ∉ S) then 1 else 0

/-- The total decrease in cut weight. -/
def loss (T : V → V → V → ℝ) (S : Finset V) : ℝ :=
  ∑ v, ∑ a, ∑ b, turn S v a b * T v a b

/-- The part of the edge va that enters a pair at v. -/
def used (T : V → V → V → ℝ) (v a : V) : ℝ := ∑ b, T v a b

/-- The new edges after all shortcuts. -/
def joined (T : V → V → V → ℝ) (a b : V) : ℝ := ∑ v, T v a b

/-- Replace the paired edges with the shortcuts. -/
def residual (x : V → V → ℝ) (T : V → V → V → ℝ) (a b : V) : ℝ :=
  x a b - used T a b - used T b a + joined T a b

/-- Each side of a protected cut contains a vertex of R. -/
def ProtectedCut (R S : Finset V) : Prop :=
  (S ∩ R).Nonempty ∧ (Sᶜ ∩ R).Nonempty

/-- A partial set of shortcuts. Each center is in the complement of R. -/
structure PartialTurns (x : V → V → ℝ) (R : Finset V) (T : V → V → V → ℝ) : Prop where
  nonneg : ∀ v a b, 0 ≤ T v a b
  symm : ∀ v a b, T v a b = T v b a
  diag : ∀ v a, T v a a = 0
  cap : ∀ v a, used T v a ≤ if v ∈ R then 0 else x v a
  cuts : ∀ S, ProtectedCut R S → loss T S ≤ cutWeight x S - 2

omit [Fintype V] in
theorem turn_formula (S : Finset V) (v a b : V) :
    2 * turn S v a b = delta S v a + delta S v b - delta S a b := by
  by_cases hv : v ∈ S <;> by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
    norm_num [turn,delta,hv,ha,hb]

omit [Fintype V] in
theorem turn_symm (S : Finset V) (v a b : V) : turn S v a b = turn S v b a := by
  simp only [turn,and_comm (a := a ∈ S),and_comm (a := a ∉ S)]

variable {x : V → V → ℝ} {R : Finset V} {T : V → V → V → ℝ}

omit [DecidableEq V] in
theorem joined_symm (ht : ∀ v a b, T v a b = T v b a) (a b : V) :
    joined T a b = joined T b a := sum_congr rfl fun v _ => ht v a b

omit [DecidableEq V] in
theorem residual_symm (hx : ∀ a b, x a b = x b a)
    (ht : ∀ v a b, T v a b = T v b a) (a b : V) :
    residual x T a b = residual x T b a := by
  rw [residual,residual,hx a b,joined_symm ht a b]
  ring

omit [DecidableEq V] in
theorem used_nonneg (ht : ∀ v a b, 0 ≤ T v a b) (v a : V) : 0 ≤ used T v a :=
  sum_nonneg fun b _ => ht v a b

theorem loss_identity (ht : ∀ v a b, T v a b = T v b a) (S : Finset V) :
    loss T S = 2 * objective (delta S) (used T) - cutWeight (joined T) S := by
  have hb (v : V) : (∑ a, ∑ b, delta S v b * T v a b) =
      ∑ a, delta S v a * used T v a := by
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [used,mul_sum]
    exact sum_congr rfl fun b _ => by rw [ht v b a]
  have ha (v : V) : (∑ a, ∑ b, delta S v a * T v a b) =
      ∑ a, delta S v a * used T v a := by simp only [used,mul_sum]
  have hj : (∑ v, ∑ a, ∑ b, delta S a b * T v a b) =
      ∑ a, ∑ b, delta S a b * joined T a b := by
    rw [sum_comm]
    exact sum_congr rfl fun a _ => by rw [sum_comm]; simp only [joined,mul_sum]
  have he : 2 * loss T S = ∑ v, ∑ a, ∑ b,
      (delta S v a * T v a b + delta S v b * T v a b - delta S a b * T v a b) := by
    simp only [loss,mul_sum,← mul_assoc,turn_formula,sub_mul,add_mul]
  rw [← objective_delta (joined_symm ht)]
  simp only [sum_sub_distrib,sum_add_distrib,ha,hb,hj] at he
  unfold objective
  linarith

theorem cut_residual (hx : ∀ a b, x a b = x b a)
    (ht : ∀ v a b, T v a b = T v b a) (S : Finset V) :
    cutWeight (residual x T) S = cutWeight x S - loss T S := by
  rw [← objective_delta (residual_symm hx ht), ← objective_delta hx,loss_identity ht,
      ← objective_delta (joined_symm ht)]
  have he : (∑ v, ∑ a, delta S v a * used T a v) =
      ∑ v, ∑ a, delta S v a * used T v a := by
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun v _ => by rw [delta_symm]
  simp only [objective,residual,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,he]
  ring

#print axioms loss_identity
#print axioms cut_residual
end
end FractionalCuts
