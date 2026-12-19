import CubicDarts

/-!
# Cut limits on darts from a cubic graph

A dart map that is constant on each orbit gives a vertex map.
The number of cut darts is equal to the number of cut edges of the vertex map.
-/

namespace CutParityLaw.Triangles

open Finset RailBridge.Subdivision

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def vertexColor
    (d : (↥G.edgeSet × Bool) ≃ G.Dart)
    (f : ↥G.edgeSet × Bool → Bool) (v : V) : Bool :=
  decide (∃ p : ↥G.edgeSet × Bool, (d p).fst = v ∧ f p = true)

private theorem vertexColor_fst
    (d : (↥G.edgeSet × Bool) ≃ G.Dart)
    (R : Equiv.Perm (↥G.edgeSet × Bool))
    (hsame : ∀ p q, Same R p q ↔ (d p).fst = (d q).fst)
    {f : ↥G.edgeSet × Bool → Bool} (hf : ∀ p, f (R p) = f p)
    (p : ↥G.edgeSet × Bool) :
    vertexColor d f (d p).fst = f p := by
  rw [Bool.eq_iff_iff]
  simp only [vertexColor, decide_eq_true_eq]
  constructor
  · rintro ⟨q, hq, hfq⟩
    rcases (hsame q p).mpr hq with rfl | rfl | rfl
    · exact hfq
    · rwa [hf]
    · rwa [hf, hf]
  · exact fun hfp => ⟨p, rfl, hfp⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem dart_cross_iff
    (d : (↥G.edgeSet × Bool) ≃ G.Dart)
    (he : ∀ p, (d p).edge = p.1.val)
    (ht : ∀ p, d (p.1, !p.2) = (d p).symm)
    (z : V → Bool) (e : ↥G.edgeSet) :
    z (d (e, false)).fst ≠ z (d (e, true)).fst ↔
      ∃ u v : V, e.1 = s(u, v) ∧ z u ≠ z v := by
  have hsym : d (e, true) = (d (e, false)).symm := by
    simpa using ht (e, false)
  have hfst : (d (e, true)).fst = (d (e, false)).snd := by
    rw [hsym]
    rfl
  rw [hfst]
  constructor
  · intro hne
    exact ⟨(d (e, false)).fst, (d (e, false)).snd, (he (e, false)).symm, hne⟩
  · rintro ⟨u, v, huv, hne⟩
    have hedge : s((d (e, false)).fst, (d (e, false)).snd) = s(u, v) := by
      simpa [SimpleGraph.Dart.edge] using (he (e, false)).trans huv
    rcases Sym2.eq_iff.mp hedge with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      exact hne
    · rw [h1, h2]
      exact hne.symm

private theorem dart_cross_card
    (d : (↥G.edgeSet × Bool) ≃ G.Dart)
    (he : ∀ p, (d p).edge = p.1.val)
    (ht : ∀ p, d (p.1, !p.2) = (d p).symm)
    (z : V → Bool) :
    (univ.filter fun i : ↥G.edgeSet => z (d (i, false)).fst ≠ z (d (i, true)).fst).card =
      (univ.filter fun e : ↥G.edgeSet => ∃ u v : V, e.1 = s(u, v) ∧ z u ≠ z v).card := by
  congr 1
  ext e
  simp only [mem_filter, mem_univ, true_and]
  exact dart_cross_iff d he ht z e

/-- The vertex cut limit on `G` gives the dart cut limit for `R`. -/
theorem cubic_block_cuts
    (d : (↥G.edgeSet × Bool) ≃ G.Dart)
    (R : Equiv.Perm (↥G.edgeSet × Bool))
    (he : ∀ p, (d p).edge = p.1.val)
    (ht : ∀ p, d (p.1, !p.2) = (d p).symm)
    (hsame : ∀ p q, Same R p q ↔ (d p).fst = (d q).fst)
    (h3g : ∀ z : V → Bool, PathSubtour.Nonconstant z →
      3 ≤ (univ.filter fun e : ↥G.edgeSet => ∃ u v : V, e.1 = s(u, v) ∧ z u ≠ z v).card) :
    ∀ f : ↥G.edgeSet × Bool → Bool, (∀ p, f (R p) = f p) →
      PathSubtour.Nonconstant f →
      3 ≤ (univ.filter fun i : ↥G.edgeSet => f (i, false) ≠ f (i, true)).card := by
  intro f hf hne
  have hz : ∀ p, vertexColor d f (d p).fst = f p :=
    vertexColor_fst d R hsame hf
  obtain ⟨p, q, hpq⟩ := hne
  have hzn : PathSubtour.Nonconstant (vertexColor d f) :=
    ⟨(d p).fst, (d q).fst, by rwa [hz p, hz q]⟩
  have h3d := h3g (vertexColor d f) hzn
  rw [← dart_cross_card d he ht] at h3d
  simpa only [hz] using h3d

#print axioms cubic_block_cuts

end
end CutParityLaw.Triangles
