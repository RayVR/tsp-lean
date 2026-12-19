import SquareClasses

/-!
# Edge counts in one square

A matched square has two cross edges. A repair adds two copies of one row.
Each other square has one cross edge at the doubled end of its mandatory row.
It includes its optional row if the doubled ends agree.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I V J : Type} {v : I × Bool × Bool → V} {x : V → V → ℝ}
    {a : I → Bool}

variable [Fintype I] [DecidableEq I] [Fintype V]

def Selection.rowUse (L : Selection v x a) (D : V → Bool) (M : I → Bool)
    (z : Bool) (i : I) (s : Bool) : ℕ :=
  if M i then
    if s = L.opt i then 2 * bit (L.repair z i) else 0
  else if s = L.opt i then bit (!gap v a D i) else 1

def Selection.crossUse (L : Selection v x a) (D : V → Bool) (M : I → Bool)
    (i : I) (b : Bool) : ℕ :=
  bit (M i) + bit (D (tip v a i (!(L.opt i)) b))

variable (L : Selection v x a) {D : V → Bool} {M : I → Bool}

theorem Selection.one_cross (st : State v x a D M) (i : I) :
    ∃ b, 0 < L.crossUse D M i b := by
  have hc := st.count i (!(L.opt i))
  unfold crossUse
  by_cases h : 0 < bit (M i) + bit (D (tip v a i (!(L.opt i)) false))
  · exact ⟨false,h⟩
  exact ⟨true,by omega⟩

theorem Selection.tip_even (st : State v x a D M) (z : Bool) (i : I) (s b : Bool) :
    Even (1 + bit (D (tip v a i s b)) + L.rowUse D M z i s + L.crossUse D M i b) := by
  unfold rowUse crossUse
  cases hm : M i
  · by_cases he : s = L.opt i
    · subst s
      rw [gap_side v a D i (L.opt i)]
      cases b <;> simp only [st.unique_tip hm, ↓reduceIte, Bool.false_eq_true] <;>
        cases D (tip v a i (L.opt i) false) <;>
        cases D (tip v a i (!(L.opt i)) false) <;> decide
    have hs : s = !(L.opt i) := by cases s <;> cases hv : L.opt i <;> simp_all
    simp only [Bool.false_eq_true,↓reduceIte,if_neg he]
    rw [hs]
    cases D (tip v a i (!(L.opt i)) b) <;> decide
  simp only [st.off hm, ↓reduceIte]
  split <;> cases L.repair z i <;> decide

#print axioms Selection.tip_even

end
end SquareAxes
