import Fifths
import SixResidues

/-!
# The cuts of denominator six

Descent to denominator five gives a minimum of thirteen internal splits.
The parity and residue bounds give a contradiction.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

/-- Each triple projection satisfies all cuts of denominator six. -/
theorem sixths (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V) :
    Denominator 6 (used U) := by
  by_contra hf
  obtain ⟨W,fw,dw,T,r,L,q,g,hw,_,ht,hm,hl,he,_,_,⟨_,hg,hgap⟩,
    ⟨⟨hratio,_,hdesc⟩,_⟩,heven,hrem,_,hdiam,_,_,_,hbad⟩ :=
    reduced_obstruction hu hn (by decide : 2 ≤ 6) hf
  have hsplit := hdesc (fifths ht hw)
  have hg5 : g = 5 := by omega
  subst g
  refine six_residue_exclusion ht hw r L q hm hl he (by omega) (by omega) hrem
    (heven (by decide)) ?_ hbad
  intro i j
  have := hdiam i j
  omega

#print axioms sixths
end
end HalfCuts
