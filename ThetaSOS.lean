import CliqueSquares
import MatchingLift

/-!
A product of odd matching moments satisfies each cut localizer.
A new row and column supply the constant monomial for the variance estimate.
Their zero coefficient does not change the quadratic form.
-/

namespace ThetaFrame
open Finset CliqueMoments SubtourSquares DetourTransfer

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
  {d k : ℕ} {σ : H × I → H × I}

/-- The three forced links and all clique factors satisfy the ordered square system. -/
theorem Wide.squares (hσ : Wide (5*d+20) σ) (hb : Robust (5*d+20) σ)
    (hcard : Fintype.card I = 2*k+1) (hd : 2*(d+1) ≤ k) :
    SubtourSOS d (moment k (link σ)) := by
  have hp := MatchingLift.matching_psd hcard hd
  refine ⟨moment_empty _ _, moment_psd hp _, ?_,
    fun S _ => moment_swap k hσ.involutive hσ.separate S,
    fun S _ => moment_diag k hσ.separate S, ?_⟩
  · intro f hf T _ S y hS
    classical
    let A : Option T → Finset (City H I × City H I) := fun i => i.elim ∅ S
    let a : Option T → ℝ := fun i => i.elim 0 y
    have ha : ∀ i, (A i).card ≤ d := by
      rintro (_|i)
      · exact Nat.zero_le _
      · exact hS i
    have hc := hσ.test_cut hb hcard hd hp ha none rfl a f hf
    have hq : 0 ≤ quadratic (subtourResidual (moment k (link σ)) f) A a := by
      rw [quadratic_subtour]
      unfold quadratic
      linarith
    simpa only [quadratic,Fintype.sum_option,a,A,Option.elim_none,Option.elim_some,
      zero_mul,mul_zero,sum_const_zero,zero_add] using hq
  · intro S hS u
    apply moment_row_sum hcard hσ.separate
    exact lt_of_le_of_lt ((localPairs_card_le S u.1).trans hS) (by omega)

#print axioms Wide.squares

end ThetaFrame
