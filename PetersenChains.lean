import ChainExtreme
import ChainTours
import PetersenTours

/-!
# Six tours on square chains over the Petersen graph

The parity of the cover multiplicity gives a necessary and sufficient condition
for a specified number of equal weights.
-/

namespace Petersen

open Finset FractionalCuts RailBridge RailBridge.Subdivision RailMixture

theorem cover_iff_even (k : ℕ) : Cover rotor k ↔ Even k := by
  refine ⟨cover_even, ?_⟩
  rintro ⟨s, rfl⟩
  obtain ⟨D, hm, hc⟩ := cover_two
  let e : Fin (3 * (s + s)) ≃ Fin s × Fin (3 * 2) :=
    Fintype.equivOfCardEq (by simp; omega)
  refine ⟨fun j => D (e j).2, fun j => hm _, ?_⟩
  intro b
  rw [Finset.card_filter]
  rw [Equiv.sum_comp e (fun p => if b ∈ D p.2 then (1 : ℕ) else 0), Fintype.sum_prod_type]
  simp [sum_boole, hc]
  omega

variable {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}

theorem square_support (hn : 3 ≤ n) (t : (Edge × Fin n) × Bool → Bool)
    (r : X) (L : (Edge × Fin n) × Bool → List X)
    (hd : ∀ p q, p ≠ q → (L p).Disjoint (L q))
    (hcover : ∀ x, ∃ p, x ∈ L p) (hL : ∀ p, 2 ≤ (L p).length)
    (hcard : 3 ≤ Fintype.card X) (hnodup : ∀ p, (L p).Nodup) :
    ∃ x, x ∈ Set.extremePoints ℝ {y | SubtourFeasible y} ∧
      (∀ u v, x u v = 0 ∨ x u v = 1 / 2 ∨ x u v = 1) ∧
      (∀ c : X → X → ℝ, (∀ u v, c u v = c v u) →
        objective c x = (∑ p, line c (L p)) +
          portSum r L (squareCaps (chainPerm (by omega) rotor) t) c / 2) ∧
      EqualTours r x 2 ∧ (613 ≤ n → ¬ Supported r x 5) ∧
      ∀ k, 0 < k → 122 * k + 3 ≤ n → (EqualTours r x k ↔ Even k) := by
  have hn' : 2 ≤ n := by omega
  obtain ⟨x, hx, he, _, _, hu⟩ := square_chain_point hn' rotor rotor_ne rotor_four rotor_three
    t r L hd hcover hL hcard hnodup
  obtain ⟨hext, hhalf⟩ := square_chain_extreme hn rotor t r L hd hcover hL hcard hnodup hx he
  obtain ⟨hk, hb⟩ := chain_cover_iff hn' rotor rotor_ne rotor_four rotor_three t r L hd hcover hL
    hcard rotor_simple he
  refine ⟨x, hext, hhalf, he, hu 2 (by decide) cover_two, ?_, ?_⟩
  · intro hN hf
    have h := (hb (by simpa [Edge] using hN)).1.mp hf
    exact (by decide : ¬ Even 1) (cover_even h)
  intro k hk' hN
  exact (hk k hk' (by simpa [Edge] using hN)).trans (cover_iff_even k)

/-- One unit edge on each path gives an example on 60n cities.
The port orders are arbitrary. -/
theorem six_square_tours (hn : 613 ≤ n) (t : (Edge × Fin n) × Bool → Bool)
    (r : ((Edge × Fin n) × Bool) × Bool) :
    let L := fun p : (Edge × Fin n) × Bool => [(p, false), (p, true)]
    ∃ x, x ∈ Set.extremePoints ℝ {y | SubtourFeasible y} ∧
      (∀ u v, x u v = 0 ∨ x u v = 1 / 2 ∨ x u v = 1) ∧
      (∀ c : _ → _ → ℝ, (∀ u v, c u v = c v u) →
        objective c x = (∑ p, line c (L p)) +
          portSum r L (squareCaps (chainPerm (by omega) rotor) t) c / 2) ∧
      EqualTours r x 2 ∧ ¬ Supported r x 5 := by
  intro L
  have hd (p q) (hpq : p ≠ q) : (L p).Disjoint (L q) := by
    simp [L, hpq, List.disjoint_left]
  have hcover (u) : ∃ p, u ∈ L p := by
    obtain ⟨p, b⟩ := u
    exact ⟨p, by cases b <;> simp [L]⟩
  obtain ⟨x, he, hh, hv, h6, h5, _⟩ := square_support (by omega) t r L hd hcover
    (by simp [L]) (by simp [Edge, Fintype.card_prod]; omega) (by simp [L])
  exact ⟨x, he, hh, hv, h6, h5 hn⟩

#print axioms six_square_tours
#print axioms square_support

end Petersen
