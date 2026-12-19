import TriangleSpacing
import CubicDarts
import TriangleDistinct

/-!
# Cut bounds on cubic darts from vertex cuts

A dart map that is constant on each rotation gives a vertex map.
The cut size stays constant.
A map on remote darts assigns `false` to each endpoint of the root edge.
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

/-- Vertex cut bounds on `G` give the dart cut bounds for `R` and `r`. -/
theorem cubic_block_cuts
    (d : (↥G.edgeSet × Bool) ≃ G.Dart)
    (R : Equiv.Perm (↥G.edgeSet × Bool))
    (ht : ∀ p, d (p.1, !p.2) = (d p).symm)
    (hsame : ∀ p q, Same R p q ↔ (d p).fst = (d q).fst)
    (r : ↥G.edgeSet)
    (h3g : ∀ z : V → Bool, PathSubtour.Nonconstant z →
      3 ≤ (univ.filter fun i : ↥G.edgeSet => z (d (i,false)).fst ≠ z (d (i,true)).fst).card)
    (h4g : ∀ z : V → Bool,
      (∃ u v : V, z u = true ∧ z v = true ∧ u ≠ v) →
      (∃ u v : V, z u = false ∧ z v = false ∧ u ≠ v) →
      4 ≤ (univ.filter fun i : ↥G.edgeSet => z (d (i,false)).fst ≠ z (d (i,true)).fst).card) :
    (∀ f : ↥G.edgeSet × Bool → Bool, (∀ p, f (R p) = f p) →
      PathSubtour.Nonconstant f →
      3 ≤ (univ.filter fun i : ↥G.edgeSet => f (i,false) ≠ f (i,true)).card) ∧
    (∀ f : ↥G.edgeSet × Bool → Bool, (∀ p, f (R p) = f p) →
      (∀ p, f p = true → remote R r p = true) →
      (∃ p q, f p = true ∧ f q = true ∧ ¬ Same R p q) →
      4 ≤ (univ.filter fun i : ↥G.edgeSet => f (i,false) ≠ f (i,true)).card) := by
  constructor
  · intro f hf hne
    have hz : ∀ p, vertexColor d f (d p).fst = f p :=
      vertexColor_fst d R hsame hf
    obtain ⟨p, q, hpq⟩ := hne
    have hzn : PathSubtour.Nonconstant (vertexColor d f) :=
      ⟨(d p).fst, (d q).fst, by rwa [hz p, hz q]⟩
    simpa only [hz] using h3g (vertexColor d f) hzn
  · intro f hf hrem htwo
    have hz : ∀ p, vertexColor d f (d p).fst = f p :=
      vertexColor_fst d R hsame hf
    obtain ⟨p, q, hp, hq, hns⟩ := htwo
    have htrue : ∃ u v : V, vertexColor d f u = true ∧ vertexColor d f v = true ∧ u ≠ v :=
      ⟨(d p).fst, (d q).fst, by rw [hz]; exact hp, by rw [hz]; exact hq,
        fun h => hns ((hsame p q).mpr h)⟩
    have hfalse_end (b : Bool) : vertexColor d f (d (r, b)).fst = false := by
      rw [hz]
      cases hfb : f (r, b)
      · rfl
      · have hr := hrem (r, b) hfb
        simp [remote] at hr
    have hne_ends : (d (r, false)).fst ≠ (d (r, true)).fst := by
      have hsym : d (r, true) = (d (r, false)).symm := by
        simpa using ht (r, false)
      rw [hsym]
      exact (d (r, false)).fst_ne_snd
    have hfalse : ∃ u v : V, vertexColor d f u = false ∧ vertexColor d f v = false ∧ u ≠ v :=
      ⟨(d (r, false)).fst, (d (r, true)).fst, hfalse_end false, hfalse_end true, hne_ends⟩
    simpa only [hz] using h4g (vertexColor d f) htrue hfalse

#print axioms cubic_block_cuts

end
end CutParityLaw.Triangles
