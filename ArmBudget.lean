import ArmResidue
import TreeLeaves

/-!
# Arm error budget

The rounded arm payment controls the total distance and rounding error.
-/

namespace HalfCuts

open Finset FractionalCuts CutObjectives

noncomputable section

/-- The arm payment equals the scaled price minus the two endpoint lengths. -/
theorem arm_payment {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : SubtourFeasible x) {k : ℕ} (hk : 0 < k)
    (q : V → ℕ) (D : V → V → ℕ)
    (he : ∀ a b, Even (D a b + q a + q b)) :
    objective (fun a b => ((armError k q D a b + D a b : ℕ) : ℝ)) x =
      2 * (k : ℝ) * objective (fun a b => (armPrice k q D a b : ℝ)) x -
        2 * ∑ a, (q a : ℝ) := by
  rw [eq_sub_iff_add_eq,← objective_ends hx,← objective_mul,← objective_add]
  congr 1
  funext a b
  norm_cast
  rw [← add_assoc,arm_total hk q D a b (he a b)]

/-- An arm inequality violation gives an error budget below eight periods. -/
theorem arm_budget {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : SubtourFeasible x) {k : ℕ} (hk : 0 < k)
    (q : V → ℕ) (D : V → V → ℕ)
    (he : ∀ a b, Even (D a b + q a + q b)) (l : ℕ)
    (hl : l < 3 * (k - 1))
    (hfail : objective (fun a b => (armPrice k q D a b : ℝ)) x <
      (((l + ∑ a, q a) ⌈/⌉ k : ℕ) : ℝ)) :
    objective (fun a b => ((armError k q D a b + D a b : ℕ) : ℝ)) x <
      8 * ((k - 1 : ℕ) : ℝ) := by
  let N := l + ∑ a, q a
  have hgap : k * (N ⌈/⌉ k) - N < k := by
    rw [Nat.ceilDiv_eq_add_pred_div]
    have hdiv := Nat.mul_div_le (N + k - 1) k
    omega
  have hk_one : 1 ≤ k := hk
  have hgap_le : k * (N ⌈/⌉ k) - N ≤ k - 1 := by omega
  have hNle : N ≤ k * (N ⌈/⌉ k) :=
    (ceilDiv_le_iff_le_mul hk).1 le_rfl
  have hgap_cast :
      (k : ℝ) * ((N ⌈/⌉ k : ℕ) : ℝ) - (N : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, ← Nat.cast_sub hNle]
    exact_mod_cast hgap_le
  have hl_cast : (l : ℝ) < 3 * ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast hl
  have hpay := arm_payment hx hk q D he
  have hNcast : (N : ℝ) = (l : ℝ) + ∑ a, (q a : ℝ) := by
    simp [N, Nat.cast_sum]
  have hprice : objective (fun a b => (armPrice k q D a b : ℝ)) x <
      ((N ⌈/⌉ k : ℕ) : ℝ) := by
    simpa [N] using hfail
  have hk_real : 0 < (2 : ℝ) * k := by positivity
  have hscaled := mul_lt_mul_of_pos_left hprice hk_real
  rw [hNcast] at hgap_cast
  rw [hpay]
  linarith

#print axioms arm_payment
#print axioms arm_budget

end

end HalfCuts
