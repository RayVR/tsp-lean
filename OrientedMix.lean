import OrientedPay

/-!
# Oriented cut bounds with degree two

All certificates use the same pairing. The cut slack gives a bound on
center turns. The residual triangle pays for the difference
between the two orientations.
-/

namespace FractionalCuts
open Finset CutObjectives
noncomputable section

variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J]
variable {S : J → Finset V} {w : J → ℝ} {R d x : V → V → ℝ} {T : V → V → V → ℝ}

/-- For symmetric edge weights, sum the residual and the cut prices. -/
theorem OrientedBound.value (h : OrientedBound S w R d)
    (hs : ∀ a b, x a b = x b a) :
    2 * objective d x = 2 * objective R x + ∑ j, w j * cutWeight x (S j) := by
  have he : d = fun a b => R a b + (1/2 : ℝ) * ∑ j, w j * delta (S j) a b := by
    funext a b
    rw [h.price]
    ring
  rw [he,objective_add,objective_mul,objective_sum]
  simp only [objective_mul,objective_delta hs]
  ring

theorem OrientedBound.mix_lower (h : OrientedBound S w R d)
    (hx : SubtourFeasible x) (ht : FullTurns x T)
    (hb : ∀ A : Finset V, 2 ≤ A.card → A ≠ univ →
      oneLoss T A ≤ 2 * (cutWeight x A - 2))
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/3) :
    (1+r) * (∑ j, w j) ≤ objective d (mix x T r) := by
  have h0 : 0 ≤ objective R x := mul_nonneg (by norm_num)
    (sum_nonneg fun a _ => sum_nonneg fun b _ => mul_nonneg (h.nonneg a b) (hx.nonneg a b))
  have hs (j : J) : 2 ≤ cutWeight x (S j) :=
    hx.subtour _ (card_pos.mp (lt_of_lt_of_le (by decide) (h.large j).1)) (h.large j).2
  have hi (j : J) (_ : j ∈ univ) :
      2*(1+r)*w j ≤ w j * cutWeight (mix x T r) (S j) +
        r * (w j * (loss T (S j) - 2 * oneLoss T (S j))) := by
    rw [ht.mix_cut hx]
    have hn : 0 ≤ 1-3*r := by linarith
    have hj := hb _ (h.large j).1 (h.large j).2
    have hp : 2*(1+r) ≤ (1+r)*cutWeight x (S j) - 2*r*oneLoss T (S j) := by
      linarith [mul_nonneg hn (sub_nonneg.mpr (hs j)),mul_le_mul_of_nonneg_left hj hr]
    linarith [mul_le_mul_of_nonneg_left hp (h.weights j)]
  have hl := sum_le_sum hi
  simp only [sum_add_distrib,← mul_sum] at hl
  have hm : objective R (mix x T r) =
      (1-r)*objective R x + r*objective R (joined T) := by
    simp only [objective,mix,mul_add,mul_left_comm (R _ _) (1-r),
      mul_left_comm (R _ _) r,← mul_sum,sum_add_distrib]
    ring
  have he := h.value (ht.mix_feasible hx hr hr').symm
  linarith [mul_le_mul_of_nonneg_left (h.signed_payment ht) hr,
    mul_nonneg (show 0 ≤ 1-3*r by linarith) h0]

/-- One fractional point satisfies the oriented bounds for all index sizes. -/
theorem oriented_mixture (hx : SubtourFeasible x) (hn : 3 ≤ Fintype.card V)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/3) :
    ∃ y, SubtourFeasible y ∧
      (∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
        (∀ a b d, c a d ≤ c a b + c b d) →
        objective c y ≤ (1+r)*objective c x) ∧
      ∀ {I : Type} [Fintype I] {A : I → Finset V} {u : I → ℝ} {C p : V → V → ℝ},
        OrientedBound A u C p → (1+r)*(∑ i, u i) ≤ objective p y := by
  obtain ⟨T,ht,hb⟩ := balanced_turns hx hn
  exact ⟨mix x T r,ht.mix_feasible hx hr hr',fun c => ht.mix_cost hr c,
    fun h => h.mix_lower hx ht hb hr hr'⟩

#print axioms OrientedBound.mix_lower
#print axioms oriented_mixture
end
end FractionalCuts
