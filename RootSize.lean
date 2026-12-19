import CubicBlockCuts

/-!
# Edge count from the three-cut limit

Each endpoint of a root edge gives a singleton cut that has a minimum of three edges.
The intersection of the two cuts contains only the root edge.
Thus, the graph has a minimum of five edges.
-/

namespace CutParityLaw.Triangles

open Finset

private def singletonCut {V : Type} [DecidableEq V] (a x : V) : Bool :=
  decide (x = a)

private theorem mem_of_singletonCut {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {a : V} {e : ↥G.edgeSet}
    (h : ∃ u v : V, e.1 = s(u, v) ∧ singletonCut a u ≠ singletonCut a v) :
    a ∈ e.1 := by
  rcases h with ⟨u, v, huv, hne⟩
  rw [huv, Sym2.mem_iff]
  by_cases hu : u = a
  · exact Or.inl hu.symm
  · by_cases hv : v = a
    · exact Or.inr hv.symm
    · simp [singletonCut, hu, hv] at hne

/-- A graph that has a root edge and the three-cut limit has a minimum of five edges. -/
theorem five_le_edge_card_of_cut {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (h3g : ∀ z : V → Bool, PathSubtour.Nonconstant z →
      3 ≤ (univ.filter fun e : ↥G.edgeSet => ∃ u v : V, e.1 = s(u, v) ∧ z u ≠ z v).card)
    (r : ↥G.edgeSet) : 5 ≤ Fintype.card ↥G.edgeSet := by
  rcases r with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := G.ne_of_adj (G.mem_edgeSet.mp he)
    have ha : PathSubtour.Nonconstant (singletonCut a) :=
      ⟨a, b, by simp [singletonCut, hab.symm]⟩
    have hb : PathSubtour.Nonconstant (singletonCut b) :=
      ⟨b, a, by simp [singletonCut, hab]⟩
    let Sa := univ.filter fun f : ↥G.edgeSet =>
      ∃ u v : V, f.1 = s(u, v) ∧ singletonCut a u ≠ singletonCut a v
    let Sb := univ.filter fun f : ↥G.edgeSet =>
      ∃ u v : V, f.1 = s(u, v) ∧ singletonCut b u ≠ singletonCut b v
    have hSa : 3 ≤ Sa.card := h3g (singletonCut a) ha
    have hSb : 3 ≤ Sb.card := h3g (singletonCut b) hb
    have hinter : (Sa ∩ Sb).card ≤ 1 := by
      have hsub : Sa ∩ Sb ⊆ {(⟨s(a, b), he⟩ : ↥G.edgeSet)} := by
        intro f hf
        simp only [mem_inter, mem_filter, mem_univ, true_and, mem_singleton, Sa, Sb] at hf ⊢
        apply Subtype.ext
        have hfa : a ∈ f.1 := mem_of_singletonCut hf.1
        have hfb : b ∈ f.1 := mem_of_singletonCut hf.2
        rcases f with ⟨g, _⟩
        induction g using Sym2.ind with
        | _ x y =>
          rw [Sym2.mem_iff] at hfa hfb
          rcases hfa with rfl | rfl <;> rcases hfb with rfl | rfl
          · exact (hab rfl).elim
          · rfl
          · exact Sym2.eq_swap
          · exact (hab rfl).elim
      exact (card_le_card hsub).trans (by simp)
    have hunion : (Sa ∪ Sb).card ≤ Fintype.card ↥G.edgeSet := card_le_univ _
    have hsum := card_union_add_card_inter Sa Sb
    omega

#print axioms five_le_edge_card_of_cut

end CutParityLaw.Triangles
