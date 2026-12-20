import CycleBoundary
import GapGraph

/-!
# Four sides across a rail cut

A rail has one color at its two ends. One mixed site cannot be a separator for the two colors.
Thus each nonconstant rail cut changes color four or more times on the cycles.
-/

namespace CyclePorts

open Finset

/-- The site cut hypothesis gives four or more cycle sides across each nonconstant rail cut. -/
theorem four_sides_of_cut {V E : Type} {k : ℕ} [NeZero k]
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (p : (E × Bool) ≃ (V × Fin k)) (C : Equiv.Perm (E × Bool))
    (hC : ∀ j, p (C j) = ((p j).1, (p j).2 + 1))
    (hloop : ∀ e, (p (e, false)).1 ≠ (p (e, true)).1)
    (ha : CircuitSwitch.After (fun z => (p z).1) ∅)
    (f : E → Bool) (hf : PathSubtour.Nonconstant f) :
    4 ≤ (univ.filter fun j : E × Bool => f j.1 ≠ f (C j).1).card := by
  let g (x : V × Fin k) : Bool := f (p.symm x).1
  have hg (j : E × Bool) : g (p j) = f j.1 := by simp [g]
  apply circle_count p C hC (d := 2) f g hg
  let X := univ.filter fun v : V => ∃ i j : Fin k, g (v, i) ≠ g (v, j)
  by_contra hsmall
  change ¬ 2 ≤ X.card at hsmall
  have hx1 : X.card ≤ 1 := by omega
  have hpure (b : Bool) : ∃ u : V, ∀ i : Fin k, g (u, i) = b := by
    obtain ⟨e, he⟩ := both_colors f hf b
    have hor (s : Bool) :
        (∀ i : Fin k, g ((p (e, s)).1, i) = b) ∨ (p (e, s)).1 ∈ X := by
      by_cases ha : ∀ i : Fin k, g ((p (e, s)).1, i) = b
      · exact Or.inl ha
      · right
        push_neg at ha
        obtain ⟨i, hi⟩ := ha
        refine mem_filter.mpr ⟨mem_univ _, i, (p (e, s)).2, ?_⟩
        rw [Prod.mk.eta, hg, he]
        exact hi
    by_cases h0 : (p (e, false)).1 ∈ X
    · have h1 : (p (e, true)).1 ∉ X := fun h1 =>
        (by omega : ¬1 < X.card) (one_lt_card.mpr ⟨_, h0, _, h1, hloop e⟩)
      exact ⟨(p (e, true)).1, (hor true).resolve_right h1⟩
    · exact ⟨(p (e, false)).1, (hor false).resolve_right h0⟩
  let P (b : Bool) := univ.filter fun v : V => ∀ i : Fin k, g (v,i) = b
  have hP (b) : (P b).Nonempty := by
    obtain ⟨v,hv⟩ := hpure b
    exact ⟨v,mem_filter.mpr ⟨mem_univ _, hv⟩⟩
  have hd : Disjoint (P false) (P true) := by
    refine disjoint_left.mpr fun v hv hw => ?_
    exact Bool.false_ne_true (((mem_filter.mp hv).2 0).symm.trans ((mem_filter.mp hw).2 0))
  have hsep := ha _ _ (hP false) (hP true) hd (by
    intro e _ b h₀ h₁
    have h := (mem_filter.mp h₀).2 (p (e,b)).2
    have h' := (mem_filter.mp h₁).2 (p (e,!b)).2
    simp only [Prod.mk.eta,hg] at h h'
    exact Bool.false_ne_true (h.symm.trans h'))
  have hsub : (P false ∪ P true)ᶜ ⊆ X := by
    intro v hv
    by_contra hx
    have h (i : Fin k) : g (v,i) = g (v,0) :=
      Classical.byContradiction fun hn => hx (mem_filter.mpr ⟨mem_univ v,i,0,hn⟩)
    apply mem_compl.mp hv
    cases ht : g (v,0)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,fun i => (h i).trans ht⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,fun i => (h i).trans ht⟩)
  have hle := hsep.trans (card_le_card hsub)
  omega

#print axioms four_sides_of_cut

end CyclePorts
