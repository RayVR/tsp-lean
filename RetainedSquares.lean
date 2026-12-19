import SquareWeights
import SquareAxes

/-!
# Kept squares

The squares with light weight `1 / 2` give a `SquareAxes.Point` for `squareTable`.
Each fractional edge connects a corner to the next corner or the previous corner.
-/

namespace FundamentalMatch

open Finset FractionalCuts

/-- Squares with light weight `1 / 2` give a `SquareAxes.Point` for `squareTable`. -/
theorem retained_squares {I W : Type} [Fintype I] [Fintype W] [DecidableEq W]
    {v : (I × Bool × Bool) ≃ W} {M H L : W → W}
    (hMH : ∀ p, M p ≠ H p) (hML : ∀ p, M p ≠ L p) (hHL : ∀ p, H p ≠ L p)
    (hv : ∀ i b d, H (v (i,b,d)) = v (i,b,!d))
    (hw : ∀ i b d, L (v (i,b,d)) = v (i,!b,d))
    {a : I → ℝ} (ha : ∀ i, a i = 0 ∨ a i = 1/2)
    (hx : SubtourFeasible (squareTable v M H L a)) :
    ∃ (K : Type) (_ : Fintype K) (u : K × Bool × Bool → W),
      SquareAxes.Point u (squareTable v M H L a) := by
  classical
  let K := {i : I // a i = 1/2}
  let u : K × Bool × Bool → W := fun x => v (x.1.1, x.2)
  refine ⟨K, inferInstance, u, { feasible := hx, injective := ?_, half := ?_, support := ?_ }⟩
  · rintro ⟨⟨i₁, hi₁⟩, p₁⟩ ⟨⟨i₂, hi₂⟩, p₂⟩ h
    have h' := v.injective h
    cases h'
    rfl
  · rintro ⟨i, hi⟩ ⟨b, d⟩
    simp only [u, squareTable, v.symm_apply_apply, hi]
    cases b <;> cases d
    · rw [show v (i, SquareAxes.next (false, false)) = H (v (i, false, false)) from
        (hv i false false).symm, table_H _ hMH hHL]
      norm_num
    · rw [show v (i, SquareAxes.next (false, true)) = L (v (i, false, true)) from
        (hw i false true).symm, table_L _ hML hHL]
    · rw [show v (i, SquareAxes.next (true, false)) = L (v (i, true, false)) from
        (hw i true false).symm, table_L _ hML hHL]
    · rw [show v (i, SquareAxes.next (true, true)) = H (v (i, true, true)) from
        (hv i true true).symm, table_H _ hMH hHL]
      norm_num
  · intro x y hpos hlt
    obtain ⟨⟨i, b, d⟩, rfl⟩ := v.surjective x
    simp only [squareTable, v.symm_apply_apply] at hpos hlt
    by_cases hM : y = M (v (i, b, d))
    · rw [hM, table_M _ hMH hML] at hlt
      exact absurd hlt (lt_irrefl 1)
    by_cases hH : y = H (v (i, b, d))
    · rw [hH, table_H _ hMH hHL] at hpos hlt
      have hi : a i = 1 / 2 := by
        rcases ha i with h0 | h1
        · linarith
        · exact h1
      subst hH
      rw [hv]
      cases b <;> cases d
      · exact ⟨⟨i, hi⟩, (false, false), Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨⟨i, hi⟩, (false, false), Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨⟨i, hi⟩, (true, true), Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨⟨i, hi⟩, (true, true), Or.inl ⟨rfl, rfl⟩⟩
    by_cases hL : y = L (v (i, b, d))
    · rw [hL, table_L _ hML hHL] at hpos hlt
      have hi : a i = 1 / 2 := by
        rcases ha i with h0 | h1
        · linarith
        · exact h1
      subst hL
      rw [hw]
      cases b <;> cases d
      · exact ⟨⟨i, hi⟩, (true, false), Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨⟨i, hi⟩, (false, true), Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨⟨i, hi⟩, (true, false), Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨⟨i, hi⟩, (false, true), Or.inr ⟨rfl, rfl⟩⟩
    · rw [table_other _ hM hH hL] at hpos
      exact absurd hpos (lt_irrefl 0)

#print axioms retained_squares

end FundamentalMatch
