import SubtourMoments

namespace LiftedSubtour
open Finset LiteralLifting

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {d : ℕ} {m n : Finset (V × V) → ℝ}

omit [DecidableEq V] in
theorem feasible.combine {p q a b : ℝ} {x y : V → V → ℝ}
    (hx : feasible p x) (hy : feasible q y) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    feasible (a * p + b * q) (fun u v => a * x u v + b * y u v) where
  nonneg_q := add_nonneg (mul_nonneg ha hx.nonneg_q) (mul_nonneg hb hy.nonneg_q)
  nonneg_x := fun u v => add_nonneg
    (mul_nonneg ha (hx.nonneg_x u v)) (mul_nonneg hb (hy.nonneg_x u v))
  le_q := fun u v => add_le_add
    (mul_le_mul_of_nonneg_left (hx.le_q u v) ha)
    (mul_le_mul_of_nonneg_left (hy.le_q u v) hb)
  symm := fun u v => by rw [hx.symm u v,hy.symm u v]
  diag := fun u => by simp [hx.diag,hy.diag]
  row_sum := fun u => by
    rw [sum_add_distrib,← mul_sum,← mul_sum,hx.row_sum,hy.row_sum]
    ring
  subtour := fun f hf => by
    simp only [sum_add_distrib,← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left (hx.subtour f hf) ha,
      mul_le_mul_of_nonneg_left (hy.subtour f hf) hb]

/-- A convex combination of two signed lifts satisfies the same tests. -/
theorem Signed.combine (hm : Signed d m) (hn : Signed d n) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Signed d (fun S => a * m S + b * n S) := by
  refine ⟨by simp [hm.normalized,hn.normalized,hab],?_⟩
  intro S N hs
  simp only [eval_add,eval_const_mul]
  exact (hm.tests S N hs).combine (hn.tests S N hs) ha hb

#print axioms Signed.combine
end LiftedSubtour
