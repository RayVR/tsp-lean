import StableTrees.Walks
import FactorBridges.Tours

/-!
# Three tours after the expansion of paths

The paths can have arbitrary lengths, including zero.
On one Euler circuit the three sets of changes work for every price.
-/

namespace RailBridge.StableTrees
open Finset
noncomputable section

open Uniform Paired Subdivision Subdivision.LineCore Chords
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {R : Equiv.Perm (I × Bool)} {A : Finset (I × Bool)} {K : ℕ}

theorem alternating (h : Single R) :
    ∃ A : Finset (I × Bool), ∀ p, p ∈ A ↔ R p ∉ A := by
  obtain ⟨U,hU⟩ := h.columns
  refine ⟨univ.filter fun p => code U univ p = 0,fun p => ?_⟩
  have he := code_step hU univ p
  simp only [mem_univ,if_true] at he
  simp only [mem_filter,mem_univ,true_and]
  exact (show ∀ x y : ZMod 2, y - x = 1 → (x = 0 ↔ ¬y = 0) by decide) _ _ he

theorem three_rows (hR : ∀ p, p.1 ≠ (R p).1)
    (hg : Quartic (edge R)) (hx : Layers.Expands (edge R) K)
    (h6 : SixCuts (edge R)) (ht : FactorSwap.Girth (edge R) 4)
    (ha : ∀ p, p ∈ A ↔ R p ∉ A)
    (hw : ∀ U : Finset I, U.Nonempty → U ≠ univ →
      (∀ e ∈ A, e.1 ∈ U ↔ (R e).1 ∈ U) → width K ≤ (border (edge R) U).card)
    (hb : ∀ U : Finset I, U.Nonempty → U ≠ univ →
      (∀ e ∈ Aᶜ, e.1 ∈ U ↔ (R e).1 ∈ U) → 8 ≤ (border (edge R) U).card) :
    ∃ f : Fin (3*1) → I × Bool → ℕ,
      SplitRows R 2 f ∧ (∀ i, portTotal R f i = 2) ∧ ∀ p, ∑ j, f j p = 2 := by
  obtain ⟨f,he,hc,hu,hb,ho⟩ := three_walks hg hR hx h6 ht
    (FactorBridges.alternating_degree hR ha) hw hb
  exact FactorBridges.rows_of_walks hR ha he hc hu hb ho

theorem girth_rows (hR : ∀ p, p.1 ≠ (R p).1)
    (hg : Quartic (edge R)) (hx : Layers.Expands (edge R) K)
    (ht : FactorSwap.Girth (edge R) (threshold K))
    (ha : ∀ p, p ∈ A ↔ R p ∉ A) :
    ∃ f : Fin (3*1) → I × Bool → ℕ,
      SplitRows R 2 f ∧ (∀ i, portTotal R f i = 2) ∧ ∀ p, ∑ j, f j p = 2 := by
  obtain ⟨f,he,hc,hu,hb,ho⟩ := large_girth hg hR hx ht
    (FactorBridges.alternating_degree hR ha)
  exact FactorBridges.rows_of_walks hR ha he hc hu hb ho

/-- The three sets work for all nonnegative prices on the Euler circuit. -/
theorem common_changes (hR : ∀ p, p.1 ≠ (R p).1)
    (hg : Quartic (edge R)) (hx : Layers.Expands (edge R) K)
    (ht : FactorSwap.Girth (edge R) (threshold K)) (h : Single R) :
    ∃ D : Fin 3 → Finset I,
      (∀ i, (univ.filter fun j => i ∈ D j).card = 2) ∧
      ∀ U, Columns R U → ∀ w : I × Bool → ℝ, (∀ p, 0 ≤ w p) →
        (∑ j, cheaper R U w (D j)) ≤ 2 * ∑ p, w p := by
  obtain ⟨A,ha⟩ := alternating h
  obtain ⟨f,hf,ht,hb⟩ := girth_rows hR hg hx ht ha
  obtain ⟨D,hd,hw⟩ := FactorSwap.changes_with_load (m := 1) hR hf ht
    (B := fun _ => 2) (fun p => (hb p).le) h
  exact ⟨D,hd,fun U hu w hp => by simpa only [Nat.cast_ofNat,← mul_sum] using hw U hu w hp⟩

open TSPRealTours RailMixture FractionalCuts
variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] {L : I → List V}

theorem three_tours (hR : ∀ p, p.1 ≠ (R p).1)
    (hg : Quartic (edge R)) (hx : Layers.Expands (edge R) K)
    (h6 : SixCuts (edge R)) (ht : FactorSwap.Girth (edge R) 4)
    (ha : ∀ p, p ∈ A ↔ R p ∉ A)
    (hw : ∀ U : Finset I, U.Nonempty → U ≠ univ →
      (∀ e ∈ A, e.1 ∈ U ↔ (R e).1 ∈ U) → width K ≤ (border (edge R) U).card)
    (hb : ∀ U : Finset I, U.Nonempty → U ≠ univ →
      (∀ e ∈ Aᶜ, e.1 ∈ U ↔ (R e).1 ∈ U) → 8 ≤ (border (edge R) U).card)
    (r : V) (hcover : ∀ v, ∃ i, v ∈ L i) (hL : ∀ i, 1 ≤ (L i).length)
    {x : V → V → ℝ} (hv : ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
      objective c x = (∑ i, line c (L i)) + portSum r L R c / 2) :
    ∃ l : Fin 3 → List V, (∀ j, IsTour r (l j)) ∧
      ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
        (∀ u v, 0 ≤ c u v) → (∀ u v z, c u z ≤ c u v + c v z) →
        (∑ j, pathCost c r (l j) r) ≤ 4 * objective c x := by
  obtain ⟨f,hf,ht,hb⟩ := three_rows hR hg hx h6 ht ha hw hb
  exact FactorBridges.tours_of_rows hR hf ht hb r hcover hL hv

/-- A common girth threshold before path expansion gives three fixed tours. -/
theorem girth_tours (hR : ∀ p, p.1 ≠ (R p).1)
    (hg : Quartic (edge R)) (hx : Layers.Expands (edge R) K)
    (ht : FactorSwap.Girth (edge R) (threshold K)) (ha : ∀ p, p ∈ A ↔ R p ∉ A)
    (r : V) (hcover : ∀ v, ∃ i, v ∈ L i) (hL : ∀ i, 1 ≤ (L i).length)
    {x : V → V → ℝ} (hv : ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
      objective c x = (∑ i, line c (L i)) + portSum r L R c / 2) :
    ∃ l : Fin 3 → List V, (∀ j, IsTour r (l j)) ∧
      ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
        (∀ u v, 0 ≤ c u v) → (∀ u v z, c u z ≤ c u v + c v z) →
        (∑ j, pathCost c r (l j) r) ≤ 4 * objective c x := by
  obtain ⟨f,hf,ht,hb⟩ := girth_rows hR hg hx ht ha
  exact FactorBridges.tours_of_rows hR hf ht hb r hcover hL hv

#print axioms three_rows
#print axioms common_changes
#print axioms three_tours
#print axioms girth_tours

end
end RailBridge.StableTrees
