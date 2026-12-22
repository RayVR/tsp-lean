import MarkedRows

/-!
# The common edges of two flows

The common edges of two binary flows give the same boundary in the two colors.
This boundary supplies marked rows when one flow detects it.
-/

namespace RailBridge.Binary

open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {x y : E → ZMod 2}

/-- The mark at a vertex is the parity of the common incident edges. -/
def overlap (g : E → V × V) (x y : E → ZMod 2) (v : V) : ZMod 2 :=
  ∑ e ∈ Paired.star g v, x e * y e

omit [DecidableEq E] in
/-- The second flow realizes the marks from the common incident edges. -/
theorem Flow.realizes_overlap (hy : Flow g y) :
    RealizesMarks g x y (overlap g x y) := by
  intro a u
  unfold overlap
  rw [star_boundary]
  have hone : (∑ e, if x e = 1 then y e * diff g u e else 0) =
      ∑ e, x e * y e * diff g u e := by
    apply sum_congr rfl
    intro e _
    generalize x e = q
    fin_cases q <;> simp
  have hsplit :
      (∑ e, if x e = 0 then y e * diff g u e else 0) +
        (∑ e, if x e = 1 then y e * diff g u e else 0) = 0 := by
    calc
      _ = ∑ e, y e * diff g u e := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro e _
        generalize x e = q
        fin_cases q <;> simp
      _ = 0 := hy u
  fin_cases a
  · rw [← hone, ← sub_eq_zero, CharTwo.sub_eq_add]
    exact hsplit
  · exact hone

omit [DecidableEq E] in
/-- An exchange of the flows gives the same marks. -/
theorem Flow.realizes_overlap_symm (hx : Flow g x) :
    RealizesMarks g y x (overlap g x y) := by
  have hxy : overlap g y x = overlap g x y := by
    funext v
    apply sum_congr rfl
    intro e _
    rw [mul_comm]
  rw [← hxy]
  exact hx.realizes_overlap

variable {s t : V} {A B : V → E}

/-- A detected overlap with opposite endpoint charges gives independent marked rows. -/
theorem Flow.independentTriple_of_overlap (hg : Paired.Quartic g) (hy : Flow g y)
    (hm : ∀ v, A v ∈ Paired.star g v ∧ B v ∈ Paired.star g v ∧ y (A v) ≠ y (B v))
    (h : ∃ x : E → ZMod 2, Flow g x ∧ DetectsMarks g x (overlap g x y) ∧
      overlap g x y s = 1 ∧ overlap g x y t = 0) :
    ∃ X, Paired.IndependentTriple g s t A B X := by
  obtain ⟨x, hx, hd, hs, ht⟩ := h
  have hr : RealizesMarks g x y (overlap g x y) := hy.realizes_overlap
  have he : EvenState g univ := by
    have hp : Paired.Parity g (fun _ => false) := by intro v; simp
    simpa [Paired.color] using Paired.even_color hp hg false
  have hh : TwoTransfers g x y := hd.transfers hr hx he
  exact hh.rows hg hx hr (fun v => Or.inr (hm v).2.2) hs ht

#print axioms Flow.realizes_overlap
#print axioms Flow.realizes_overlap_symm
#print axioms Flow.independentTriple_of_overlap

end
end RailBridge.Binary
