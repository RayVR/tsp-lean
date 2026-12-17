import OrientedMix

/-!
Interpolation keeps the full base objective in each oriented bound.
-/

namespace FractionalCuts

open Finset CutObjectives

noncomputable section

variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J]
variable {S : J → Finset V} {w : J → ℝ} {R d x : V → V → ℝ}

/-- An oriented bound is a lower bound for each feasible point. -/
theorem OrientedBound.lower (h : OrientedBound S w R d) (hx : SubtourFeasible x) :
    (∑ i, w i) ≤ objective d x := by
  have hresidual : 0 ≤ objective R x := by
    unfold objective
    exact mul_nonneg (by norm_num) (sum_nonneg fun a _ =>
      sum_nonneg fun b _ => mul_nonneg (h.nonneg a b) (hx.nonneg a b))
  have hcuts : 2 * (∑ i, w i) ≤ ∑ i, w i * cutWeight x (S i) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    have hcut : 2 ≤ cutWeight x (S i) :=
      hx.subtour _ (card_pos.mp (lt_of_lt_of_le (by decide) (h.large i).1))
        (h.large i).2
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hcut (h.weights i)
  have hvalue := h.value hx.symm
  linarith

omit [DecidableEq V] in
private theorem mix_interpolate {T : V → V → V → ℝ} (r : ℝ) :
    objective d (mix x T r) =
      (1 - 3 * r) * objective d x + 3 * r * objective d (mix x T (1 / 3)) := by
  have hpoint (a b : V) : mix x T r a b =
      (1 - 3 * r) * x a b + 3 * r * mix x T (1 / 3) a b := by
    unfold mix
    ring
  have hfun : mix x T r = fun a b =>
      (1 - 3 * r) * x a b + 3 * r * mix x T (1 / 3) a b := by
    funext a b
    exact hpoint a b
  rw [hfun]
  unfold objective
  simp only [mul_add, mul_left_comm (d _ _) (1 - 3 * r),
    mul_left_comm (d _ _) (3 * r), sum_add_distrib, ← mul_sum]
  ring

/-- Interpolation gives one point with the stronger oriented lower bounds. -/
theorem interpolated_mixture (hx : SubtourFeasible x) (hn : 3 ≤ Fintype.card V)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 3) :
    ∃ y, SubtourFeasible y ∧
      (∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
        (∀ a b d, c a d ≤ c a b + c b d) →
        objective c y ≤ (1 + r) * objective c x) ∧
      ∀ {I : Type} [Fintype I] {A : I → Finset V} {u : I → ℝ}
        {C p : V → V → ℝ}, OrientedBound A u C p →
        (1 - 3 * r) * objective p x + 4 * r * (∑ i, u i) ≤ objective p y := by
  obtain ⟨T, ht, hb⟩ := balanced_turns hx hn
  refine ⟨mix x T r, ht.mix_feasible hx hr hr', fun c => ht.mix_cost hr c, ?_⟩
  intro I _ A u C p hbound
  have honeThird : (0 : ℝ) ≤ 1 / 3 := by norm_num
  have honeThird' : (1 / 3 : ℝ) ≤ 1 / 3 := le_rfl
  have hend := hbound.mix_lower hx ht hb honeThird honeThird'
  have h3r : 0 ≤ 3 * r := mul_nonneg (by norm_num) hr
  have hscaled := mul_le_mul_of_nonneg_left hend h3r
  rw [mix_interpolate (d := p) (x := x) (T := T) r]
  linarith

#print axioms OrientedBound.lower
#print axioms interpolated_mixture

end

end FractionalCuts
