import FiveBranches
import ReducedObstruction

/-!
# The cuts of denominator five

A strict violation would have a gap of four. No residual pattern for this gap satisfies
the bound from five periods and the median bound.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

/-- Each triple projection satisfies all cuts of denominator five. -/
theorem fifths (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V) :
    Denominator 5 (used U) := by
  by_contra hf
  obtain ⟨W,fw,dw,T,r,L,q,g,hw,_,ht,hm,hl,he,_,_,⟨hmin,hg,hgap⟩,
    ⟨_,htwo⟩,_,hrem,_,hdiam,_,_,_,hbad⟩ :=
    reduced_obstruction hu hn (by decide : 2 ≤ 5) hf
  have hg4 : g = 4 := by omega
  subst g
  apply five_branch ht hw r L q hm hl he _ (by omega) (by omega) _ hbad
  · intro i j
    have := hdiam i j
    omega
  unfold fiveResidueMass
  omega

#print axioms fifths
end
end HalfCuts
