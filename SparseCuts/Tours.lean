import SparseCuts.Walks
import StableTrees.Tours

/-!
# Three fixed tours for arbitrary path lengths

A cut of width sixteen can separate two arbitrarily large sets
if some edge of the first factor crosses the cut.
-/

namespace RailBridge.SparseCuts
open Finset
noncomputable section

open Uniform Paired Subdivision Subdivision.LineCore Chords
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {R : Equiv.Perm (I × Bool)} {A : Finset (I × Bool)} {t : ℕ}

theorem three_rows (hR : ∀ p, p.1 ≠ (R p).1)
    (hg : Quartic (edge R)) (ht : FactorSwap.Girth (edge R) 6)
    (hw : Width (edge R) 4 10) (hr : 2 ≤ t) (hw' : Width (edge R) t 16)
    (ha : ∀ p, p ∈ A ↔ R p ∉ A)
    (hb : ∀ U : Finset I, U.Nonempty → U ≠ univ →
      (∀ e ∈ A, e.1 ∈ U ↔ (R e).1 ∈ U) → 4 * cost t ≤ (border (edge R) U).card) :
    ∃ f : Fin (3*1) → I × Bool → ℕ,
      SplitRows R 2 f ∧ (∀ i, portTotal R f i = 2) ∧ ∀ p, ∑ j, f j p = 2 := by
  obtain ⟨f,he,hc,hu,hb,ho⟩ := three_walks hg hR ht hw hr hw'
    (FactorBridges.alternating_degree hR ha) hb
  exact FactorBridges.rows_of_walks hR ha he hc hu hb ho

open TSPRealTours RailMixture FractionalCuts
variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] {L : I → List V}

theorem three_tours (hR : ∀ p, p.1 ≠ (R p).1)
    (hg : Quartic (edge R)) (ht : FactorSwap.Girth (edge R) 6)
    (hw : Width (edge R) 4 10) (hr : 2 ≤ t) (hw' : Width (edge R) t 16)
    (ha : ∀ p, p ∈ A ↔ R p ∉ A)
    (hb : ∀ U : Finset I, U.Nonempty → U ≠ univ →
      (∀ e ∈ A, e.1 ∈ U ↔ (R e).1 ∈ U) → 4 * cost t ≤ (border (edge R) U).card)
    (r : V) (hcover : ∀ v, ∃ i, v ∈ L i) (hL : ∀ i, 1 ≤ (L i).length)
    {x : V → V → ℝ} (hv : ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
      objective c x = (∑ i, line c (L i)) + portSum r L R c / 2) :
    ∃ l : Fin 3 → List V, (∀ j, IsTour r (l j)) ∧
      ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
        (∀ u v, 0 ≤ c u v) → (∀ u v z, c u z ≤ c u v + c v z) →
        (∑ j, pathCost c r (l j) r) ≤ 4 * objective c x := by
  obtain ⟨f,hf,ht,hb⟩ := three_rows hR hg ht hw hr hw' ha hb
  exact FactorBridges.tours_of_rows hR hf ht hb r hcover hL hv

/-- For a single cap circuit one choice of changes suffices at all prices. -/
theorem common_changes (hR : ∀ p, p.1 ≠ (R p).1)
    (hg : Quartic (edge R)) (ht : FactorSwap.Girth (edge R) 6)
    (hw : Width (edge R) 4 10) (hr : 2 ≤ t) (hw' : Width (edge R) t 16)
    (ha : ∀ p, p ∈ A ↔ R p ∉ A)
    (hb : ∀ U : Finset I, U.Nonempty → U ≠ univ →
      (∀ e ∈ A, e.1 ∈ U ↔ (R e).1 ∈ U) → 4 * cost t ≤ (border (edge R) U).card) (h : Single R) :
    ∃ D : Fin 3 → Finset I,
      (∀ i, (univ.filter fun j => i ∈ D j).card = 2) ∧
      ∀ U, Columns R U → ∀ w : I × Bool → ℝ, (∀ p, 0 ≤ w p) →
        (∑ j, cheaper R U w (D j)) ≤ 2 * ∑ p, w p := by
  obtain ⟨f,hf,ht,hb⟩ := three_rows hR hg ht hw hr hw' ha hb
  obtain ⟨D,hd,hw⟩ := FactorSwap.changes_with_load (m := 1) hR hf ht
    (B := fun _ => 2) (fun p => (hb p).le) h
  exact ⟨D,hd,fun U hu w hp => by simpa only [Nat.cast_ofNat,← mul_sum] using hw U hu w hp⟩

#print axioms three_tours
#print axioms common_changes

end
end RailBridge.SparseCuts
