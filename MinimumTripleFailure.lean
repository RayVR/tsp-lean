import AllDenominators
import PackingBase
import ShrinkTriples

/-!
# A minimum obstruction to the tour hull

A failure has an extreme witness of minimum order.
Each contraction at a tight shore then admits a decomposition into tours.
-/

namespace FractionalCuts
open Finset TSPRealTours TourHull
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A smallest failure has integer counts and resists each positive multiplier.
All its smaller two-marker contractions lie in the tour hull. -/
theorem minimum_triple_failure {r : V} (hn : 3 ≤ Fintype.card V)
    (hf : ¬ ∀ U, TripleWeights U → used U ∈ convexHull ℝ (points r)) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (s : W) (U : W → W → W → ℝ)
      (q : ℕ) (m : W → W → W → ℕ),
      5 ≤ Fintype.card W ∧ Fintype.card W ≤ Fintype.card V ∧
      U ∈ Set.extremePoints ℝ {T | TripleWeights T} ∧
      used U ∉ convexHull ℝ (points s) ∧
      q ≤ (Fintype.card W ^ 3).factorial ∧ TripleCounts q m ∧
      (∀ i j l, 3 * (q:ℝ) * U i j l = m i j l) ∧
      (∀ t : ℕ, 0 < t → ¬ Packed s (t*q) (fun i j l => t * m i j l)) ∧
      (∃ S : Finset W, 3 ≤ S.card ∧ 2 ≤ Sᶜ.card ∧
        tripleMass U S = 2 * ((S.card:ℝ) - 2)) ∧
      (∀ S : Finset W, 3 ≤ S.card → 2 ≤ Sᶜ.card →
        tripleMass U S = 2 * ((S.card:ℝ) - 2) →
        ∃ T : (Fin 2 ⊕ {v // v ∉ S}) → (Fin 2 ⊕ {v // v ∉ S}) →
            (Fin 2 ⊕ {v // v ∉ S}) → ℝ,
          TripleWeights T ∧
          (∀ a, used T ∈ convexHull ℝ (points a)) ∧
          (∀ a b : {v // v ∉ S}, used T (.inr a) (.inr b) = used U a b) ∧
          (∀ (i : Fin 2) (b : {v // v ∉ S}),
            used T (.inl i) (.inr b) = (∑ a ∈ S, used U a b) / 2) ∧
          used T (.inl 0) (.inl 1) = 2 - cutWeight (used U) S / 2) := by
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
  have hbad : ¬ ∀ U ∈ Set.extremePoints ℝ {T : W → W → W → ℝ | TripleWeights T},
      used U ∈ convexHull ℝ (points s) := fun h => hfail (extreme_triples_suffice s h)
  push_neg at hbad
  obtain ⟨U,he,hout⟩ := hbad
  obtain ⟨q,hq,hbound,hint⟩ := extreme_tripleWeights_denominator he
  choose m hm using hint
  refine ⟨W,inferInstance,inferInstance,s,U,q,m,hw5,hcard.le.trans (Nat.find_min' hex hv),
    he,hout,hbound,he.1.counts hq hm,hm,?_,extreme_tripleWeights_has_tight_cut hw5 he,?_⟩
  · intro t ht hp
    apply hout
    apply hp.in_hull hw3 (Nat.mul_pos ht hq)
    intro i j l
    rw [Nat.cast_mul,Nat.cast_mul,← hm]
    ring
  intro S hs hc ht
  obtain ⟨T,hT,h4,hlt,hedges⟩ := shrink_tight_triples he.1 S hs hc ht
  refine ⟨T,hT,fun a => ?_,hedges⟩
  by_contra h
  exact Nat.find_min hex (hlt.trans_eq hcard)
    ⟨_,inferInstance,inferInstance,a,le_trans (by decide : 3 ≤ 4) h4,rfl,fun hall => h (hall T hT)⟩

#print axioms minimum_triple_failure
end
end FractionalCuts
