import SubtourSquares

/-!
A quadratic test of a linear constraint is a linear combination of quadratic tests.
The sum counts each cut edge in the two directions.
-/

namespace DetourTransfer
open Finset Localizing

/-- The value of a quadratic moment test. -/
noncomputable def quadratic {E T : Type*} [DecidableEq E] [Fintype T]
    (F : Finset E → ℝ) (S : T → Finset E) (y : T → ℝ) : ℝ :=
  ∑ i : T, ∑ j : T, y i * y j * F (S i ∪ S j)

theorem quadratic_add {E T : Type*} [DecidableEq E] [Fintype T]
    (F G : Finset E → ℝ) (S : T → Finset E) (y : T → ℝ) :
    quadratic (fun U => F U + G U) S y = quadratic F S y + quadratic G S y := by
  unfold quadratic
  simp only [mul_add, sum_add_distrib]

theorem quadratic_sub {E T : Type*} [DecidableEq E] [Fintype T]
    (F G : Finset E → ℝ) (S : T → Finset E) (y : T → ℝ) :
    quadratic (fun U => F U - G U) S y = quadratic F S y - quadratic G S y := by
  unfold quadratic
  simp only [mul_sub, sum_sub_distrib]

theorem quadratic_const_mul {E T : Type*} [DecidableEq E] [Fintype T]
    (c : ℝ) (F : Finset E → ℝ) (S : T → Finset E) (y : T → ℝ) :
    quadratic (fun U => c * F U) S y = c * quadratic F S y := by
  unfold quadratic
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

theorem quadratic_finset_sum {E T J : Type*} [DecidableEq E] [Fintype T]
    (s : Finset J) (F : J → Finset E → ℝ) (S : T → Finset E) (y : T → ℝ) :
    quadratic (fun U => ∑ a ∈ s, F a U) S y =
      ∑ a ∈ s, quadratic (F a) S y := by
  unfold quadratic
  simp only [Finset.mul_sum]
  calc
    (∑ i : T, ∑ j : T, ∑ a ∈ s, y i * y j * F a (S i ∪ S j)) =
        ∑ i : T, ∑ a ∈ s, ∑ j : T, y i * y j * F a (S i ∪ S j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
    _ = ∑ a ∈ s, ∑ i : T, ∑ j : T, y i * y j * F a (S i ∪ S j) := by
          rw [Finset.sum_comm]

theorem quadratic_linearResidual {E T : Type*} [DecidableEq E] [Fintype T]
    (F : Finset E → ℝ) (constant : ℝ) (s : Finset E) (coeff : E → ℝ)
    (S : T → Finset E) (y : T → ℝ) :
    quadratic (linearResidual F constant s coeff) S y =
      constant * quadratic F S y +
        ∑ e ∈ s, coeff e * quadratic (fun U => F (insert e U)) S y := by
  unfold linearResidual
  rw [quadratic_add, quadratic_const_mul]
  rw [show quadratic (fun U => ∑ e ∈ s, coeff e * F (insert e U)) S y =
      ∑ e ∈ s, quadratic (fun U => coeff e * F (insert e U)) S y from
    quadratic_finset_sum s (fun e U => coeff e * F (insert e U)) S y]
  refine congrArg (constant * quadratic F S y + ·) ?_
  refine Finset.sum_congr rfl fun e _ =>
    quadratic_const_mul (coeff e) (fun U => F (insert e U)) S y

/-- The cut test in terms of its constant part and each edge form. -/
theorem quadratic_subtour {V T : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    (m : Finset (V × V) → ℝ) (f : V → Bool) (S : T → Finset (V × V)) (y : T → ℝ) :
    quadratic (SubtourSquares.subtourResidual m f) S y =
      -2 * quadratic m S y +
      (1 / 2 : ℝ) * ∑ u, ∑ v ∈ univ.filter (fun v => f u ≠ f v),
        quadratic (fun U => m (insert (u,v) U)) S y := by
  unfold SubtourSquares.subtourResidual
  rw [quadratic_linearResidual,← Finset.mul_sum,
    ← SubtourSquares.sum_cutEdges f (fun u v => quadratic (fun U => m (insert (u,v) U)) S y)]

#print axioms quadratic_subtour

end DetourTransfer
