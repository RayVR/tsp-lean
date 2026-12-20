import BinaryFees
import OrderedFees

/-!
# Bridge bound criterion on a pentagon

Each port weight `p j` is nonnegative, and the sum of `p` is `1`.
Two local bounds characterize the `2 / 3` bridge bound for all real price vectors.
Each weight `p j` is not more than `1 / 3`.
Each adjacent sum `p j + p (j + 1)` is not less than `1 / 3` and not more than `1 / 2`.
-/

namespace CircuitSwitch

open Finset

private lemma bridgeCharge_shift_arg (s : Fin 5 → ℝ) (j r : Fin 5) :
    bridgeCharge (fun i => s (i - j)) (j + r) = bridgeCharge s r := by
  have h (c : Fin 5) : j + r + c - j = r + c := by abel
  simp only [bridgeCharge, price, fee, add_sub_cancel_left, h]

private lemma bound_shift (p : Fin 5 → ℝ)
    (h : ∀ s : Fin 5 → ℝ, (∑ k, p k * bridgeCharge s k) ≤ 2/3 * ∑ k, s k)
    (j : Fin 5) (s : Fin 5 → ℝ) :
    (∑ r, p (j + r) * bridgeCharge s r) ≤ 2/3 * ∑ r, s r := by
  have hl : (∑ r, p (j + r) * bridgeCharge s r) =
      ∑ k, p k * bridgeCharge (fun i => s (i - j)) k :=
    Fintype.sum_equiv (Equiv.addLeft j) _ _ fun r => by
      simp [bridgeCharge_shift_arg]
  have hr : (∑ r, s r) = ∑ k, s (k - j) :=
    Fintype.sum_equiv (Equiv.addLeft j) _ _ fun r => by
      simp
  rw [hl, hr]
  exact h (fun i => s (i - j))

/-- The `2 / 3` bridge bound holds for all real price vectors if and only if the local bounds hold.
Each `p j` is not more than `1 / 3`, and each `p j + p (j + 1)` is from `1 / 3` to `1 / 2`. -/
theorem bridge_bound_iff (p : Fin 5 → ℝ) (hp : ∀ j, 0 ≤ p j) (ht : ∑ j, p j = 1) :
    (∀ s : Fin 5 → ℝ, (∑ j, p j * bridgeCharge s j) ≤ 2/3 * ∑ j, s j) ↔
      (∀ j, p j ≤ 1/3) ∧ ∀ j, 1/3 ≤ p j + p (j+1) ∧ p j + p (j+1) ≤ 1/2 := by
  constructor
  · intro h
    have hsum (j : Fin 5) :
        p j + p (j + 1) + p (j + 2) + p (j + 3) + p (j + 4) = 1 := by
      have hs : (∑ r : Fin 5, p (j + r)) = 1 :=
        (Fintype.sum_equiv (Equiv.addLeft j) _ _ fun _ => rfl).trans ht
      rw [Fin.sum_univ_five, add_zero] at hs
      exact hs
    refine ⟨fun j => ?_, fun j => ⟨?_, ?_⟩⟩
    · have h1 := bound_shift p h j ![1, 0, 0, 0, 1]
      rw [Fin.sum_univ_five, Fin.sum_univ_five, add_zero] at h1
      simp only [bridgeCharge, charge, price, fee, Fin.isValue, Fin.reduceAdd,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
      norm_num at h1
      linarith [hsum j]
    · have h3 := bound_shift p h j ![0, 1, 1, 1, 1]
      rw [Fin.sum_univ_five, Fin.sum_univ_five, add_zero] at h3
      simp only [bridgeCharge, charge, price, fee, Fin.isValue, Fin.reduceAdd,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h3
      norm_num at h3
      linarith [hsum j]
    · have h2 := bound_shift p h j ![1, 1, 0, 0, 1]
      rw [Fin.sum_univ_five, Fin.sum_univ_five, add_zero] at h2
      simp only [bridgeCharge, charge, price, fee, Fin.isValue, Fin.reduceAdd,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h2
      norm_num at h2
      linarith [hsum j]
  · rintro ⟨hmax, hadj⟩ s
    exact binary_bridge_rule p hp ht (binary_bridge_bound p hp ht hmax hadj) s

#print axioms bridge_bound_iff

end CircuitSwitch
