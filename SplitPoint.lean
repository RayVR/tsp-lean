import SplitPair

/-!
# Fractional deletion of one metric vertex

One subtour point on `Option W` gives a dominating subtour point on `W`.
For each symmetric metric, the objective cannot increase.
-/

namespace FractionalCuts

open Finset

noncomputable section

variable {W : Type} [Fintype W] [DecidableEq W]

/-- Remove `none` from one fractional metric instance. -/
theorem fractional_metric_deletion
    (hcard : 2 ≤ Fintype.card W) {x : Option W → Option W → ℝ}
    (hx : SubtourFeasible x) :
    ∃ z : W → W → ℝ, SubtourFeasible z ∧
      (∀ i j, x (some i) (some j) ≤ z i j) ∧
      ∀ c : Option W → Option W → ℝ,
        (∀ a b, c a b = c b a) →
        (∀ a b d, c a d ≤ c a b + c b d) →
        objective (fun i j ↦ c (some i) (some j)) z ≤ objective c x := by
  let z₀ : W → W → ℝ := fun i j ↦ x (some i) (some j)
  have hs₀ : ∀ i j, z₀ i j = z₀ j i := fun i j ↦ hx.symm _ _
  have hd₀ : ∀ i, z₀ i i = 0 := fun i ↦ hx.diag_zero _
  have hn₀ : ∀ i j, 0 ≤ z₀ i j := fun i j ↦ hx.nonneg _ _
  have hr₀ : ∀ i, ∑ j, z₀ i j ≤ 2 := by
    intro i
    have hrow := hx.row_sum (some i)
    rw [Fintype.sum_option] at hrow
    dsimp [z₀]
    linarith [hx.nonneg (some i) none]
  have hdef₀ : ∀ A : Finset W, A.Nonempty → A ≠ univ →
      2 ≤ 2 * (A.card : ℝ) - crossWeight z₀ A A := by
    intro A hA _
    let S : Finset (Option W) := A.image some
    have hS : S.Nonempty := hA.image _
    have hnone : none ∉ S := by simp [S]
    have hSproper : S ≠ univ := by
      intro he
      exact hnone (he.symm ▸ mem_univ none)
    have hc := hx.subtour S hS hSproper
    rw [cutWeight_eq_two_mul_card_sub hx.row_sum] at hc
    have hcardS : S.card = A.card := card_image_of_injective A (Option.some_injective W)
    rw [hcardS] at hc
    simpa [S, z₀, crossWeight] using hc
  obtain ⟨z, hlower, hz⟩ :=
    exists_dominating_subtour hcard z₀ hs₀ hd₀ hn₀ hr₀ hdef₀
  refine ⟨z, hz, hlower, ?_⟩
  intro c hs ht
  have hc : ∀ i j, c (some i) (some j) ≤ c none (some i) + c none (some j) := by
    intro i j
    have h := ht (some i) none (some j)
    rw [hs (some i) none] at h
    exact h
  have hrow : ∀ i, ∑ j, (z i j - z₀ i j) = x (some i) none := by
    intro i
    have hxrow := hx.row_sum (some i)
    rw [Fintype.sum_option] at hxrow
    rw [sum_sub_distrib, hz.row_sum]
    dsimp [z₀]
    linarith
  have hp := split_price (fun i j ↦ c (some i) (some j))
    (fun i ↦ c none (some i)) (fun i ↦ x (some i) none)
    z₀ z hc hlower hs₀ hz.symm hrow
  have heq : objective c x =
      objective (fun i j ↦ c (some i) (some j)) z₀ +
        ∑ i, c none (some i) * x (some i) none := by
    unfold objective
    rw [Fintype.sum_option]
    simp_rw [Fintype.sum_option]
    rw [hx.diag_zero]
    simp only [mul_zero, zero_add]
    have hstar : (∑ i, c none (some i) * x none (some i)) =
        ∑ i, c none (some i) * x (some i) none := by
      apply sum_congr rfl
      intro i _
      rw [hx.symm none (some i)]
    rw [hstar]
    rw [sum_add_distrib]
    dsimp [z₀]
    have hother : (∑ i, c (some i) none * x (some i) none) =
        ∑ i, c none (some i) * x (some i) none := by
      apply sum_congr rfl
      intro i _
      rw [hs (some i) none]
    rw [hother]
    ring
  rw [heq]
  exact hp

#print axioms fractional_metric_deletion

end

end FractionalCuts
