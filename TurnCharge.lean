import CombCharge
import FullTurns

/-!
# Total charge of a system of turns

A charge on one arm counts the initial edge weight. Two charges give
four times the undirected cost. The cut bound requires two vertices in the complement.
-/

namespace FractionalCuts
open Finset CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {x : V → V → ℝ} {T : V → V → V → ℝ}

/-- Sum the charges with the weights of the ordered pairs. -/
def payment (T q : V → V → V → ℝ) : ℝ := ∑ v, ∑ a, ∑ b, q v a b * T v a b

omit [DecidableEq V] in
theorem payment_add (T p q : V → V → V → ℝ) :
    payment T (fun v a b => p v a b + q v a b) = payment T p + payment T q := by
  simp only [payment,add_mul,sum_add_distrib]

omit [DecidableEq V] in
theorem payment_sum {J : Type} (T : V → V → V → ℝ) (s : Finset J)
    (p : J → V → V → V → ℝ) :
    payment T (fun v a b => ∑ j ∈ s, p j v a b) = ∑ j ∈ s, payment T (p j) := by
  simp only [payment,sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_comm

namespace FullTurns

variable (h : FullTurns x T)
include h

theorem pay_mono {p q : V → V → V → ℝ} (hp : ∀ v a b, a ≠ b → p v a b ≤ q v a b) :
    payment T p ≤ payment T q := by
  refine sum_le_sum fun v _ => sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  by_cases hab : a = b
  · subst b
    rw [h.diag,mul_zero,mul_zero]
  exact mul_le_mul_of_nonneg_right (hp v a b hab) (h.nonneg _ _ _)

theorem arms (c : V → V → ℝ) :
    payment T (fun v a b => c v a + c v b) = 4 * objective c x := by
  have ha (v : V) : (∑ a, ∑ b, c v a * T v a b) = ∑ a, c v a * x v a := by
    exact sum_congr rfl fun a _ => by rw [← mul_sum,← used,h.rows]
  have hb (v : V) : (∑ a, ∑ b, c v b * T v a b) = ∑ a, c v a * x v a := by
    rw [sum_comm,← ha v]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [h.symm v b a]
  simp only [payment,add_mul,sum_add_distrib,ha,hb,objective]
  ring

theorem charge_le (hx : SubtourFeasible x) (A : Finset V) (ha : A.Nonempty)
    (hb : 2 ≤ Aᶜ.card) : payment T (charge A) ≤ 4 * (cutWeight x A - 2) := by
  by_cases hA : 2 ≤ A.card
  · simpa only [payment,loss,charge,if_pos hA] using h.cuts A hA hb
  · have hne : A ≠ univ := fun he => by simp [he] at hb
    simp only [payment,charge,if_neg hA,zero_mul,sum_const_zero]
    linarith [hx.subtour A ha hne]

theorem loss_nonneg (S : Finset V) : 0 ≤ loss T S :=
  sum_nonneg fun v _ => sum_nonneg fun a _ => sum_nonneg fun b _ =>
    mul_nonneg (turn_nonneg S v a b) (h.nonneg v a b)

end FullTurns

#print axioms FullTurns.arms
#print axioms FullTurns.charge_le
end
end FractionalCuts
