import SplitPair
import FractionalSubdivision

/-!
# Fractional deletion and the converse to subdivision

Each feasible point with one additional city comes from the subdivision
of one unit of weight on the other cities. The representation keeps every
denominator of the point. Its choice is independent of the metric.
-/

namespace FractionalCuts

open Finset PairMeanCost
noncomputable section

variable {W : Type} [Fintype W] [DecidableEq W]

omit [Fintype W] [DecidableEq W] in
private theorem scaled_diff {d : ℕ} {x y : W → W → ℝ} (hx : NatScaled d x)
    (hy : NatScaled d y) (hle : ∀ i j, y i j ≤ x i j) :
    NatScaled d (fun i j => x i j - y i j) := by
  apply natScaled_of_int (fun i j => sub_nonneg.mpr (hle i j))
  intro i j
  obtain ⟨a,ha⟩ := hx i j
  obtain ⟨b,hb⟩ := hy i j
  exact ⟨(a : ℤ)-b,by simp [mul_sub,ha,hb]⟩

omit [DecidableEq W] in
theorem scaled_subdivide {d : ℕ} {z w : W → W → ℝ} (hz : NatScaled d z)
    (hw : NatScaled d w) (hle : ∀ i j, w i j ≤ z i j) :
    NatScaled d (subdivide z w) := by
  rintro (_ | i) (_ | j)
  · exact ⟨0,by simp [subdivide]⟩
  · exact scaled_sum hw j univ
  · exact scaled_sum hw i univ
  · exact scaled_diff hz hw hle i j

/-- The choice of the old point and of its one unit of diverted weight
works for all symmetric costs and all denominators at the same time. -/
theorem exists_subdivision
    (hcard : 2 ≤ Fintype.card W) {x : Option W → Option W → ℝ}
    (hx : SubtourFeasible x) :
    ∃ z w : W → W → ℝ, SubtourFeasible z ∧ (∀ i j, w i j = w j i) ∧
      (∀ i j, 0 ≤ w i j) ∧ (∀ i j, w i j ≤ z i j) ∧ (∑ i, ∑ j, w i j) = 2 ∧
      subdivide z w = x ∧ ∀ d, NatScaled d x → NatScaled d z ∧ NatScaled d w := by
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
  obtain ⟨z, hlower, hz, hscale⟩ :=
    exists_dominating_subtour hcard z₀ hs₀ hd₀ hn₀ hr₀ hdef₀
  let w := fun i j => z i j - z₀ i j
  have hrow (i) : ∑ j, w i j = x (some i) none := by
    have hxrow := hx.row_sum (some i)
    rw [Fintype.sum_option] at hxrow
    unfold w z₀
    rw [sum_sub_distrib,hz.row_sum]
    linarith
  have hsum : ∑ i, ∑ j, w i j = 2 := by
    have h := hx.row_sum none
    rw [Fintype.sum_option,hx.diag_zero,zero_add] at h
    simpa only [hrow,hx.symm (some _) none] using h
  refine ⟨z,w,hz,fun i j => by simp [w,hz.symm,hs₀],
    fun i j => sub_nonneg.mpr (hlower i j),fun i j => sub_le_self _ (hn₀ i j),hsum,?_,?_⟩
  · funext i j
    cases i <;> cases j <;> simp only [subdivide,hrow,hx.diag_zero,hx.symm none]
    simp [w,z₀]
  intro d hd
  have h₀ : NatScaled d z₀ := fun i j => hd (some i) (some j)
  exact ⟨hscale d h₀,scaled_diff (hscale d h₀) h₀ hlower⟩

/-- Remove the city none. All old weights are lower bounds, all
denominators persist and each symmetric metric gives the cost bound. -/
theorem fractional_metric_deletion
    (hcard : 2 ≤ Fintype.card W) {x : Option W → Option W → ℝ}
    (hx : SubtourFeasible x) :
    ∃ z : W → W → ℝ, SubtourFeasible z ∧
      (∀ i j, x (some i) (some j) ≤ z i j) ∧
      (∀ d, NatScaled d x → NatScaled d z) ∧
      ∀ c : Option W → Option W → ℝ,
        (∀ a b, c a b = c b a) →
        (∀ a b d, c a d ≤ c a b + c b d) →
        objective (fun i j ↦ c (some i) (some j)) z ≤ objective c x := by
  obtain ⟨z,w,hz,hs,hn,_,_,rfl,hd⟩ := exists_subdivision hcard hx
  refine ⟨z,hz,fun i j => sub_le_self _ (hn i j),fun d h => (hd d h).1,?_⟩
  intro c hc ht
  rw [objective_subdivide z w hs c hc]
  apply le_add_of_nonneg_right
  unfold objective
  refine mul_nonneg (by norm_num) (sum_nonneg fun i _ => sum_nonneg fun j _ => ?_)
  have h := ht (some i) none (some j)
  rw [hc (some i) none] at h
  exact mul_nonneg (sub_nonneg.mpr h) (hn i j)

#print axioms exists_subdivision
#print axioms fractional_metric_deletion

end
end FractionalCuts
