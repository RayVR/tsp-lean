import CheaperColor

/-!
# A scalar subset test on one cyclic order

The half-integral bound is equivalent to a test on simple bipartite
quartic graphs. For fixed edge prices, a list of subsets can depend on
the prices. Only the inclusion count at each vertex is prescribed.
-/

namespace RailBridge.Chords

open Finset Subdivision Subdivision.LineCore FractionalCuts TSPRealTours

/-- Change the color at the two visits to each label of D. Use the
cheaper color after each color pays for its own doubled completion. -/
theorem half_integral_iff_cheaper :
    (∀ (V : Type) [Fintype V] [DecidableEq V], 3 ≤ Fintype.card V →
      ∀ (r : V) (x : V → V → ℝ), SubtourFeasible x →
      (∀ i j, ∃ m : ℕ, (2 : ℝ) * x i j = (m : ℝ)) →
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
        ∃ l, IsTour r l ∧ pathCost c r l r ≤ (4 / 3 : ℝ) * objective c x) ↔
    ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (R : Equiv.Perm (I × Bool)),
      (∀ p, p.1 ≠ (R p).1) →
      Function.Injective (fun p => s(p.1,(R p).1)) →
      (∃ z : I → Bool, ∀ p, z p.1 ≠ z (R p).1) →
      Single R →
      (∀ z : I → Bool, PathSubtour.Nonconstant z →
        4 ≤ (univ.filter fun p => z p.1 ≠ z (R p).1).card) →
      ∀ U, Columns R U →
      ∀ w : I × Bool → ℝ, (∀ p, 0 ≤ w p) →
        ∃ k, 0 < k ∧ ∃ D : Fin (3*k) → Finset I,
          (∀ i, (univ.filter fun j => i ∈ D j).card = 2*k) ∧
          (∑ j, cheaper R U w (D j)) ≤ 2*k * ∑ p, w p := by
  constructor
  · intro h I _ _ _ R hR _ _ hr h4 U hU
    exact (exact_ports_iff_cheaper hR hr hU).mp
      (half_integral_iff_exact_ports.mp h I R hR h4)
  intro h
  apply half_integral_iff_split.mpr
  apply split_iff_single_cycles.mpr
  intro I _ _ _ R hR hi hz hr h4
  obtain ⟨U,hU⟩ := Single.columns (R := R) hr
  obtain ⟨k,hk,f,hf,_⟩ := (exact_ports_iff_cheaper hR hr hU).mpr
    (h I R hR hi hz hr h4 U hU)
  have hs : SplitCover R k := ⟨f,hf⟩
  exact ⟨k,hk,hs.core⟩

#print axioms half_integral_iff_cheaper

end RailBridge.Chords
