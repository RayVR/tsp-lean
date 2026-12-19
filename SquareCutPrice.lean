import SquareLinear

/-!
# Cut weight from square weights

The two pairs of opposite sides have the same parity on each cut.
A switch thus changes the cut by zero or by two in one direction.
-/

namespace FundamentalMatch

open Finset FractionalCuts

private lemma switch_gain_bound (p q r s : Bool) :
    let g : ℝ :=
      (((if p ≠ r then (1 : ℝ) else 0) - (if p ≠ q then 1 else 0)) +
        ((if q ≠ s then 1 else 0) - (if q ≠ p then 1 else 0)) +
        ((if r ≠ p then 1 else 0) - (if r ≠ s then 1 else 0)) +
        ((if s ≠ q then 1 else 0) - (if s ≠ r then 1 else 0))) / 2
    g = 0 ∨ 2 ≤ |g| := by
  cases p <;> cases q <;> cases r <;> cases s <;> norm_num

variable {I W : Type} [Fintype I] [Fintype W] [DecidableEq W]
  (v : (I × Bool × Bool) ≃ W) (M H L : W → W)

/-- For each cut, `cutWeight` of `squareTable` is a constant value plus a sum for all squares.
Each coefficient is 0 or has a minimum absolute value of 2. -/
theorem square_cut_price (hM : IsMatching M) (hH : IsMatching H) (hL : IsMatching L)
    (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))
    (hw : ∀ i b d, L (v (i,b,d)) = v (i,!b,d)) (S : Finset W) :
    ∃ (B : ℝ) (w : I → ℝ), (∀ i, w i = 0 ∨ 2 ≤ |w i|) ∧
      ∀ a : I → ℝ, cutWeight (squareTable v M H L a) S = B + ∑ i, a i * w i := by
  classical
  let c : W → W → ℝ := CutObjectives.delta S
  obtain ⟨w, hprice, hobj⟩ := square_objective v M H L c
  refine ⟨objective c (table M H L 0), w, ?_, ?_⟩
  · intro i
    rw [hprice]
    convert switch_gain_bound
      (decide (v (i, false, false) ∈ S))
      (decide (v (i, false, true) ∈ S))
      (decide (v (i, true, false) ∈ S))
      (decide (v (i, true, true) ∈ S)) using 4 <;>
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, hv, hw,
        Bool.not_false, Bool.not_true, c, CutObjectives.delta] <;> ring
  · intro a
    have hsym (p q : W) : squareTable v M H L a p q = squareTable v M H L a q p := by
      refine var_table_symm hM hH hL (a := fun r => a (v.symm r).1) ?_ ?_ p q
      · intro r
        obtain ⟨⟨i, b, d⟩, rfl⟩ := v.surjective r
        simp [hv]
      · intro r
        obtain ⟨⟨i, b, d⟩, rfl⟩ := v.surjective r
        simp [hw]
    rw [← CutObjectives.objective_delta hsym S]
    exact hobj a

#print axioms square_cut_price

end FundamentalMatch
