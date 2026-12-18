import AllDenominators
import PackingBase
import WindowPacking
import MinimalShore
import RankOneBoundary
import BoundaryShares
import FiveCityHull

/-!
# A minimum obstruction to the tour hull

A failure has an extreme witness of minimum order.
Each contraction at a tight shore then admits a decomposition into tours.
-/

namespace FractionalCuts
open Finset TSPRealTours TourHull
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A smallest failure has integer counts and resists each positive multiplier.
All its smaller two-marker contractions lie in the tour hull. -/
theorem minimum_triple_failure {r : V} (hn : 3 ≤ Fintype.card V)
    (hf : ¬ ∀ U, TripleWeights U → used U ∈ convexHull ℝ (points r)) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (s : W) (U : W → W → W → ℝ)
      (q : ℕ) (m : W → W → W → ℕ),
      6 ≤ Fintype.card W ∧ Fintype.card W ≤ Fintype.card V ∧
      U ∈ Set.extremePoints ℝ {T | TripleWeights T} ∧
      used U ∉ convexHull ℝ (points s) ∧
      q ≤ (Fintype.card W ^ 3).factorial ∧ TripleCounts q m ∧
      (∀ i j l, 3 * (q:ℝ) * U i j l = m i j l) ∧
      (∀ t : ℕ, 0 < t → ¬ Packed s (t*q) (fun i j l => t * m i j l)) ∧
      #(heavyGraph U).edgeFinset + 2 ≤ Fintype.card W ∧
      (∃ S : Finset W, IsMinimalTightShore U S) ∧
      (∀ S : Finset W, 3 ≤ S.card → 2 ≤ Sᶜ.card →
        tripleMass U S = 2 * ((S.card:ℝ) - 2) →
        ∃ T : (Fin 2 ⊕ {v // v ∉ S}) → (Fin 2 ⊕ {v // v ∉ S}) →
            (Fin 2 ⊕ {v // v ∉ S}) → ℝ,
          TripleWeights T ∧
          (∀ a, used T ∈ convexHull ℝ (points a)) ∧
          (∀ a b : {v // v ∉ S}, used T (.inr a) (.inr b) = used U a b) ∧
          (∀ (i : Fin 2) (b : {v // v ∉ S}),
            used T (.inl i) (.inr b) = (∑ a ∈ S, used U a b) / 2) ∧
          used T (.inl 0) (.inl 1) = 2 - cutWeight (used U) S / 2 ∧
          (∃ a ∈ S, ∃ b ∈ S, ∃ c, c ≠ a ∧ c ≠ b ∧ used U a c ≠ used U b c) ∧
          (S.card = 3 → ∃ a ∈ S, ∃ i ∈ S, ∃ b ∉ S, ∃ j ∉ S,
            used U a b * used U i j ≠ used U a j * used U i b) ∧
          (S.card = 3 → ∃ i ∈ S, ∃ b ∉ S, 4 * used U i b < ∑ a ∈ S, used U a b) ∧
          (S.card = 3 →
            (∃ i ∈ S, ∃ b ∉ S, (∑ a ∈ S, used U a b) < 2 * used U i b) ∨
            (∃ i ∈ S, ∃ b ∉ S, ∃ c ∉ S, b ≠ c ∧ 0 < ∑ a ∈ S, used U a b ∧
              0 < ∑ a ∈ S, used U a c ∧
              used U i b / (∑ a ∈ S, used U a b) +
                used U i c / (∑ a ∈ S, used U a c) < 1 / 2))) := by
  classical
  let bad := fun n : ℕ => ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (s : W),
    3 ≤ n ∧ Fintype.card W = n ∧
    ¬ ∀ U, TripleWeights U → used U ∈ convexHull ℝ (points s)
  have hv : bad (Fintype.card V) := ⟨V,inferInstance,inferInstance,r,hn,rfl,hf⟩
  have hex : ∃ n, bad n := ⟨_,hv⟩
  obtain ⟨W,_,_,s,hw,hcard,hfail⟩ := Nat.find_spec hex
  have hw3 : 3 ≤ Fintype.card W := hcard.symm ▸ hw
  have hw5 : 5 ≤ Fintype.card W := by
    by_contra! hlt
    exact hfail ((triplePacking_three_or_four s (by omega)).hull hw3)
  have hw6 : 6 ≤ Fintype.card W := by
    by_contra! hlt
    exact hfail fun _ hu => hu.five_city_tour_hull (by omega) s
  have hbad : ¬ ∀ U ∈ Set.extremePoints ℝ {T : W → W → W → ℝ | TripleWeights T},
      used U ∈ convexHull ℝ (points s) := fun h => hfail (extreme_triples_suffice s h)
  push_neg at hbad
  obtain ⟨U,he,hout⟩ := hbad
  obtain ⟨q,hq,hbound,hint⟩ := extreme_tripleWeights_denominator he
  choose m hm using hint
  refine ⟨W,inferInstance,inferInstance,s,U,q,m,hw6,hcard.le.trans (Nat.find_min' hex hv),
    he,hout,hbound,he.1.counts hq hm,hm,?_,?_,exists_minimal_tight_shore hw5 he,?_⟩
  · intro t ht hp
    apply hout
    apply hp.in_hull hw3 (Nat.mul_pos ht hq)
    intro i j l
    rw [Nat.cast_mul,Nat.cast_mul,← hm]
    ring
  · by_contra! h
    have ht := he.1.packed_of_heavy_count hw5 s (by omega) hq hm
    exact hout (ht.in_hull hw3 hq hm)
  intro S hs hc ht
  obtain ⟨T,hT,h4,hlt,hext,hhalf,hedge⟩ := shrink_tight_triples he.1 S hs hc ht
  have hhull : ∀ a, used T ∈ convexHull ℝ (points a) := by
    intro a
    by_contra h
    exact Nat.find_min hex (hlt.trans_eq hcard)
      ⟨_,inferInstance,inferInstance,a,le_trans (by decide : 3 ≤ 4) h4,rfl,fun hall => h (hall T hT)⟩
  have hb (b : {v // v ∉ S}) : used T (.inl 0) (.inr b) + used T (.inl 1) (.inr b) =
      ∑ a ∈ S, used U a b := by rw [hhalf,hhalf]; ring
  refine ⟨T,hT,hhull,hext,hhalf,hedge,?_,(fun hs3 =>
    triple_boundary_obstruction he.1 hout S hs3 hc ht (hhull (.inl 0)) hext (hhalf 1)),?_,?_⟩
  · by_contra! hsym
    obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < S.card)
    obtain ⟨z,hz,heq,_⟩ := lift_exterior s S hs v hv (hhull (.inl 0))
    exact hout (hull_of_symmetric_shore s S hz he.1.feasible
      (fun a ha b hb => (heq ⟨a,ha⟩ ⟨b,hb⟩).trans (hext _ _)) hsym)
  · intro hs3
    by_contra! h
    exact hout (hull_of_boundary_quarters s S hs3 hc he.1.feasible (hhull (.inl 0)) hext hb h)
  intro hs3
  by_contra! h
  exact hout (hull_of_boundary_pairs s S hs3 hc he.1.feasible (hhull (.inl 0)) hext hb h.1 h.2)

#print axioms minimum_triple_failure
end
end FractionalCuts
