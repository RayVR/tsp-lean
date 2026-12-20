import ClearRoot
import RootConnector
import CubicBlockCuts
import ShoreReplacement
import RootSize
import TriangleCut

/-!
# Local and global connectors from a cubic graph

A clear root edge in a cubic graph with the three-cut limit has a separated matching cover.
This cover gives a connector and a regular shore at the root edge.
A four-cut limit and no squares give this local condition at each edge.
Each family of regular child shores in this connector also gives a regular shore.
-/

namespace CutParityLaw.Triangles

open Finset RailBridge RailBridge.Subdivision

noncomputable section

/-- A uniform matching cover of `R` that separates the root label `r` from each other label. -/
def SeparatedCover {I : Type} [Fintype I] [DecidableEq I]
    (R : Equiv.Perm (I × Bool)) (r : I) : Prop :=
  ∃ (k : ℕ) (D : Fin (3 * k) → Finset I), 0 < k ∧
    (∀ j, Matching R (D j)) ∧
    (∀ i, (univ.filter fun j => i ∈ D j).card = k) ∧
    (∀ i, i ≠ r → ∀ j, r ∉ D j → i ∉ D j → separate R (D j) r i)

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A clear root edge with the three-cut limit has a separated matching cover. -/
theorem clear_root_cover
    (d : (↥G.edgeSet × Bool) ≃ G.Dart)
    (R : Equiv.Perm (↥G.edgeSet × Bool))
    (he : ∀ p, (d p).edge = p.1.val)
    (ht : ∀ p, d (p.1, !p.2) = (d p).symm)
    (hR : ∀ p, p.1 ≠ (R p).1)
    (hR3 : ∀ p, R (R (R p)) = p)
    (hsame : ∀ p q, Same R p q ↔ (d p).fst = (d q).fst)
    (h3g : ∀ z : V → Bool, PathSubtour.Nonconstant z →
      3 ≤ (univ.filter fun e : ↥G.edgeSet => ∃ u v : V, e.1 = s(u, v) ∧ z u ≠ z v).card)
    (r : ↥G.edgeSet)
    (hclear : ClearRoot G r) :
    SeparatedCover R r := by
  have h3 := cubic_block_cuts d R he ht hsame h3g
  have hsize : 3 < Fintype.card ↥G.edgeSet := by
    have h5 := five_le_edge_card_of_cut h3g r
    omega
  obtain ⟨k, hk, D, hd, hfreq⟩ :=
    exists_matching_cover R hR (four_of_min_cut hR3 h3 (by decide)) hR3
  have hdist := distinct_marks hR hR3 h3 hsize hd
  refine ⟨k, D, hk, hd, hfreq, fun i hi j hrD hiD => ?_⟩
  exact clear_root_separate d R he ht hsame hclear (hd j) hi hrD hiD (hdist j i hiD)

/-- A clear root edge in a cubic graph with the three-cut limit gives a connector and a regular shore. -/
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
    (r : ↥G.edgeSet)
    (hclear : ClearRoot G r)
    (ρ : Child r → Equiv.Perm (Fin 4)) :
    Connector (openPorts R r hR hR3 ρ) (openWire R r ρ) ∧
    RegularShore (lower (openWire R r ρ)) (Prod.fst ∘ openPorts R r hR hR3 ρ) := by
  have h3 := cubic_block_cuts d R he ht hsame h3g
  have hsize : 3 < Fintype.card ↥G.edgeSet := by
    have h5 := five_le_edge_card_of_cut h3g r
    omega
  obtain ⟨k, D, hk, hd, hfreq, hsep⟩ :=
    clear_root_cover d R he ht hR hR3 hsame h3g r hclear
  exact ⟨root_connector_of_cover R r hR hR3 h3 hsize hk hd hfreq hsep ρ,
    (open_regular R r hR hR3 h3 ρ).1⟩

/-- A 3-regular graph with the three-cut limit has a dart rotation for each clear root edge. -/
theorem exists_local_cubic_connector
    (hg : G.IsRegularOfDegree 3)
    (h3g : ∀ z : V → Bool, PathSubtour.Nonconstant z →
      3 ≤ (univ.filter fun e : ↥G.edgeSet => ∃ u v : V, e.1 = s(u, v) ∧ z u ≠ z v).card) :
    ∃ (d : (↥G.edgeSet × Bool) ≃ G.Dart)
      (R : Equiv.Perm (↥G.edgeSet × Bool))
      (hR : ∀ p, p.1 ≠ (R p).1)
      (hR3 : ∀ p, R (R (R p)) = p),
      (∀ p, (d p).edge = p.1.val) ∧
      (∀ p, d (p.1, !p.2) = (d p).symm) ∧
      Simple R ∧
      (∀ p q, Same R p q ↔ (d p).fst = (d q).fst) ∧
      ∀ (r : ↥G.edgeSet), ClearRoot G r → ∀ (ρ : Child r → Equiv.Perm (Fin 4)),
        Connector (openPorts R r hR hR3 ρ) (openWire R r ρ) ∧
        RegularShore (lower (openWire R r ρ)) (Prod.fst ∘ openPorts R r hR hR3 ρ) := by
  obtain ⟨d, R, he, ht, hR, hR3, hsimp, hsame⟩ := exists_cubic_darts hg
  refine ⟨d, R, hR, hR3, he, ht, hsimp, hsame, fun r hclear ρ => ?_⟩
  exact cubic_connector d R he ht hR hR3 hsame h3g r hclear ρ

/-- A 3-regular graph with no square and a cut limit of four between vertex pairs has a dart rotation for each edge. -/
theorem exists_cubic_connector
    (hg : G.IsRegularOfDegree 3)
    (h4g : ∀ z : V → Bool,
      (∃ u v : V, z u = true ∧ z v = true ∧ u ≠ v) →
      (∃ u v : V, z u = false ∧ z v = false ∧ u ≠ v) →
      4 ≤ (univ.filter fun e : ↥G.edgeSet => ∃ u v : V, e.1 = s(u, v) ∧ z u ≠ z v).card)
    (hfour : ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a →
      a ≠ c → b ≠ d → False) :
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
  have h3g := three_of_four hg h4g
  have htri := no_triangle_of_cut hg h4g hfour
  obtain ⟨d, R, hR, hR3, he, ht, hsimp, hsame, hlocal⟩ :=
    exists_local_cubic_connector hg h3g
  exact ⟨d, R, hR, hR3, he, ht, hsimp, hsame, fun r ρ =>
    hlocal r (clear_root_of_girth htri hfour r) ρ⟩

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
    (r : ↥G.edgeSet)
    (hclear : ClearRoot G r)
    (ρ : Child r → Equiv.Perm (Fin 4))
    {W E : Child r → Type} [∀ i, Fintype (E i)]
    {a : ∀ i, Fin 4 → W i} {g : ∀ i, E i → W i × W i}
    (hs : ∀ i, Shore (g i) (a i))
    (hr : ∀ i, RegularShore (g i) (a i)) :
    Shore (join g a (openWire R r ρ)) (locate a ∘ openPorts R r hR hR3 ρ) ∧
    RegularShore (join g a (openWire R r ρ)) (locate a ∘ openPorts R r hR hR3 ρ) := by
  obtain ⟨hc, hreg⟩ := cubic_connector d R he ht hR hR3 hsame h3g r hclear ρ
  exact ⟨hc.substitute hs, hreg.substitute (open_bijective R r hR hR3 ρ) hr⟩

#print axioms clear_root_cover
#print axioms cubic_connector
#print axioms exists_local_cubic_connector
#print axioms exists_cubic_connector
#print axioms cubic_replace

end
end CutParityLaw.Triangles
