import RootConnector
import ShortCycles
import CubicBlockCuts
import TriangleSpacingGraph
import RootRegular
import ShoreReplacement

/-!
# Connector from a cubic graph

A cubic graph with no 3-cycle, no 4-cycle, and the cut bounds gives a connector at each root edge.
It also gives a regular shore for each child port order.
-/

namespace CutParityLaw.Triangles

open Finset RailBridge RailBridge.Subdivision

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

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

/-- A cubic graph with the cut and cycle bounds gives a connector and a regular shore at each root edge. -/
theorem cubic_connector
    (d : (↥G.edgeSet × Bool) ≃ G.Dart)
    (R : Equiv.Perm (↥G.edgeSet × Bool))
    (he : ∀ p, (d p).edge = p.1.val)
    (ht : ∀ p, d (p.1, !p.2) = (d p).symm)
    (hR : ∀ p, p.1 ≠ (R p).1)
    (hR3 : ∀ p, R (R (R p)) = p)
    (hsame : ∀ p q, Same R p q ↔ (d p).fst = (d q).fst)
    (h3g : ∀ z : V → Bool, PathSubtour.Nonconstant z →
      3 ≤ (univ.filter fun e : ↥G.edgeSet => ∃ u v : V, e.1 = s(u, v) ∧ z u ≠ z v).card)
    (h4g : ∀ z : V → Bool,
      (∃ u v : V, z u = true ∧ z v = true ∧ u ≠ v) →
      (∃ u v : V, z u = false ∧ z v = false ∧ u ≠ v) →
      4 ≤ (univ.filter fun e : ↥G.edgeSet => ∃ u v : V, e.1 = s(u, v) ∧ z u ≠ z v).card)
    (htri : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (hfour : ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a →
      a ≠ c → b ≠ d → False)
    (hsize : 3 < Fintype.card ↥G.edgeSet)
    (r : ↥G.edgeSet)
    (ρ : Child r → Equiv.Perm (Fin 4)) :
    Connector (openPorts R r hR hR3 ρ) (openWire R r ρ) ∧
    RegularShore (lower (openWire R r ρ)) (Prod.fst ∘ openPorts R r hR hR3 ρ) := by
  have h3d : ∀ z : V → Bool, PathSubtour.Nonconstant z →
      3 ≤ (univ.filter fun i : ↥G.edgeSet => z (d (i, false)).fst ≠ z (d (i, true)).fst).card := by
    intro z hz
    rw [dart_cross_card d he ht z]
    exact h3g z hz
  have h4d : ∀ z : V → Bool,
      (∃ u v : V, z u = true ∧ z v = true ∧ u ≠ v) →
      (∃ u v : V, z u = false ∧ z v = false ∧ u ≠ v) →
      4 ≤ (univ.filter fun i : ↥G.edgeSet => z (d (i, false)).fst ≠ z (d (i, true)).fst).card := by
    intro z ht2 hf2
    rw [dart_cross_card d he ht z]
    exact h4g z ht2 hf2
  obtain ⟨h3, hstrict⟩ := cubic_block_cuts d R ht hsame r h3d h4d
  have hshort : RootShortFree d r := root_short_free d he ht htri hfour r
  have hspace : Spaced R r := spaced_of_root_short_free d R he hsame r hshort
  exact ⟨root_connector R r hR hR3 h3 hsize hspace hstrict ρ,
    (open_regular R r hR hR3 h3 ρ).1⟩

/-- A 3-regular graph with the cut and cycle bounds has a dart rotation for the connector and regular shore. -/
theorem exists_cubic_connector
    (hg : G.IsRegularOfDegree 3)
    (h3g : ∀ z : V → Bool, PathSubtour.Nonconstant z →
      3 ≤ (univ.filter fun e : ↥G.edgeSet => ∃ u v : V, e.1 = s(u, v) ∧ z u ≠ z v).card)
    (h4g : ∀ z : V → Bool,
      (∃ u v : V, z u = true ∧ z v = true ∧ u ≠ v) →
      (∃ u v : V, z u = false ∧ z v = false ∧ u ≠ v) →
      4 ≤ (univ.filter fun e : ↥G.edgeSet => ∃ u v : V, e.1 = s(u, v) ∧ z u ≠ z v).card)
    (htri : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (hfour : ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a →
      a ≠ c → b ≠ d → False)
    (hsize : 3 < Fintype.card ↥G.edgeSet) :
    ∃ (d : (↥G.edgeSet × Bool) ≃ G.Dart)
      (R : Equiv.Perm (↥G.edgeSet × Bool))
      (hR : ∀ p, p.1 ≠ (R p).1)
      (hR3 : ∀ p, R (R (R p)) = p),
      (∀ p, (d p).edge = p.1.val) ∧
      (∀ p, d (p.1, !p.2) = (d p).symm) ∧
      Simple R ∧
      (∀ p q, Same R p q ↔ (d p).fst = (d q).fst) ∧
      ∀ (r : ↥G.edgeSet) (ρ : Child r → Equiv.Perm (Fin 4)),
        Connector (openPorts R r hR hR3 ρ) (openWire R r ρ) ∧
        RegularShore (lower (openWire R r ρ)) (Prod.fst ∘ openPorts R r hR hR3 ρ) := by
  obtain ⟨d, R, he, ht, hR, hR3, hsimp, hsame⟩ := exists_cubic_darts hg
  refine ⟨d, R, hR, hR3, he, ht, hsimp, hsame, fun r ρ => ?_⟩
  exact cubic_connector d R he ht hR hR3 hsame h3g h4g htri hfour hsize r ρ

/-- Each family of regular child shores in the cubic connector gives a regular shore. -/
theorem cubic_replace
    (d : (↥G.edgeSet × Bool) ≃ G.Dart)
    (R : Equiv.Perm (↥G.edgeSet × Bool))
    (he : ∀ p, (d p).edge = p.1.val)
    (ht : ∀ p, d (p.1, !p.2) = (d p).symm)
    (hR : ∀ p, p.1 ≠ (R p).1)
    (hR3 : ∀ p, R (R (R p)) = p)
    (hsame : ∀ p q, Same R p q ↔ (d p).fst = (d q).fst)
    (h3g : ∀ z : V → Bool, PathSubtour.Nonconstant z →
      3 ≤ (univ.filter fun e : ↥G.edgeSet => ∃ u v : V, e.1 = s(u, v) ∧ z u ≠ z v).card)
    (h4g : ∀ z : V → Bool,
      (∃ u v : V, z u = true ∧ z v = true ∧ u ≠ v) →
      (∃ u v : V, z u = false ∧ z v = false ∧ u ≠ v) →
      4 ≤ (univ.filter fun e : ↥G.edgeSet => ∃ u v : V, e.1 = s(u, v) ∧ z u ≠ z v).card)
    (htri : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (hfour : ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a →
      a ≠ c → b ≠ d → False)
    (hsize : 3 < Fintype.card ↥G.edgeSet)
    (r : ↥G.edgeSet) (ρ : Child r → Equiv.Perm (Fin 4))
    {W E : Child r → Type} [∀ i, Fintype (E i)]
    {a : ∀ i, Fin 4 → W i} {g : ∀ i, E i → W i × W i}
    (hs : ∀ i, Shore (g i) (a i))
    (hr : ∀ i, RegularShore (g i) (a i)) :
    Shore (join g a (openWire R r ρ)) (locate a ∘ openPorts R r hR hR3 ρ) ∧
    RegularShore (join g a (openWire R r ρ)) (locate a ∘ openPorts R r hR hR3 ρ) := by
  obtain ⟨hc, hreg⟩ := cubic_connector d R he ht hR hR3 hsame h3g h4g htri hfour hsize r ρ
  exact ⟨hc.substitute hs, hreg.substitute (open_bijective R r hR hR3 ρ) hr⟩

#print axioms cubic_connector
#print axioms exists_cubic_connector
#print axioms cubic_replace

end
end CutParityLaw.Triangles
