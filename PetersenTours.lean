import PetersenFactors
import PetersenRotor
import SixTours
import RailWalkCover
import RailOdd

/-!
# The minimum number of fixed tours on Petersen expansions

The spoke count excludes an odd multiplicity in a cover.
The six perfect matchings give six tours for all metrics.
-/

namespace Petersen

open Finset FractionalCuts RailBridge.Subdivision

noncomputable section

private theorem outer_hits (D : Finset Edge) (i : Fin 5) :
    Hits rotor D (outerEdge i, false) =
      (if outerEdge i ∈ D then 1 else 0) + (if outerEdge (i - 1) ∈ D then 1 else 0) +
        (if spokeEdge i ∈ D then 1 else 0) := by
  have h : (rotor (outerEdge i, false)).1 = spokeEdge i ∧
      (rotor (rotor (outerEdge i, false))).1 = outerEdge (i - 1) := by
    fin_cases i <;> decide
  simp only [Hits, h.1, h.2]
  ac_rfl

private theorem inner_hits (D : Finset Edge) (i : Fin 5) :
    Hits rotor D (innerEdge i, false) =
      (if innerEdge i ∈ D then 1 else 0) + (if innerEdge (i - 2) ∈ D then 1 else 0) +
        (if spokeEdge i ∈ D then 1 else 0) := by
  have h : (rotor (innerEdge i, false)).1 = spokeEdge i ∧
      (rotor (rotor (innerEdge i, false))).1 = innerEdge (i - 2) := by
    fin_cases i <;> decide
  simp only [Hits, h.1, h.2]
  ac_rfl

private theorem mark_cases (p : Port) :
    ∃ i : Fin 5, Same rotor (outerEdge i, false) p ∨ Same rotor (innerEdge i, false) p := by
  unfold Same
  revert p
  decide +kernel

theorem matching_iff_factor (D : Finset Edge) : Matching rotor D ↔ IsFactor D := by
  constructor
  · intro h
    exact ⟨fun i => (outer_hits D i).symm.trans (h _), fun i => (inner_hits D i).symm.trans (h _)⟩
  intro h p
  have he (q : Port) : Hits rotor D (rotor q) = Hits rotor D q := by
    unfold Hits
    rw [rotor_three]
    ac_rfl
  have hu (q : Port) (hq : Same rotor q p) (hv : Hits rotor D q = 1) : Hits rotor D p = 1 := by
    rcases hq with h | h | h <;> subst p <;> simp only [he, hv]
  obtain ⟨i, hq | hq⟩ := mark_cases p
  · exact hu _ hq ((outer_hits D i).trans (h.1 i))
  · exact hu _ hq ((inner_hits D i).trans (h.2 i))

theorem cover_even {k : ℕ} (h : Cover rotor k) : Even k := by
  obtain ⟨D, hd, he⟩ := h
  exact even_cover k (Fintype.card_fin _) D (fun i => (matching_iff_factor _).mp (hd i)) he

theorem cover_two : Cover rotor 2 := by
  obtain ⟨D, hd, he⟩ := exists_six_factors
  exact ⟨D, (fun i => (matching_iff_factor _).mpr (hd i)), he⟩

theorem no_odd_walks {k n : ℕ} (hk : Odd k) (hn : k + 3 ≤ n)
    (a : Fin (3 * k) → Edge → Fin n → ℕ)
    (ha : ∀ j, RailCuts rotor (a j)) :
    ∃ i t, 4 * k < ∑ j, a j i t := by
  by_contra! hb
  exact (Nat.not_even_iff_odd.mpr hk) (cover_even (cover_of_rail_cuts hn a ha hb))

theorem six_necessary {n : ℕ} (hn : 978 ≤ n) (r : RailBridge.Subdivision.City Edge n) :
    ∃ x, x ∈ Set.extremePoints ℝ {y | SubtourFeasible y} ∧
      (∀ a b, x a b = 0 ∨ x a b = 1 / 2 ∨ x a b = 1) ∧
      Value r rotor x ∧ EqualTours r x 2 ∧ ¬ Supported r x 5 := by
  obtain ⟨x, hx, hv⟩ := uniform_rail_point (by omega) r rotor rotor_ne rotor_four
  have ho (p) : ∃ m : ℕ, Odd m ∧ (rotor ^ m) p = p := by
    exact ⟨3, by decide, rotor_three p⟩
  obtain ⟨hext, hhalf⟩ := rail_extreme (by omega) (rail_card r (by omega)) ho hx hv
  refine ⟨x, hext, hhalf, hv,
    Cover.tours rotor_ne rotor_four rotor_three cover_two hv (by decide) (by omega), ?_⟩
  intro h
  have hu : 64 * Fintype.card Edge + 18 ≤ n := by simpa [Edge] using hn
  have he := (five_tours_iff rotor_ne rotor_four rotor_three rotor_simple hv hu).mp h
  exact (by decide : ¬ Even 1) (cover_even he)

theorem no_odd_tours {k n : ℕ} (hk : Odd k) (hn : 122 * k + 3 ≤ n)
    {r : RailBridge.Subdivision.City Edge n} {x}
    (hv : Value r rotor x) : ¬ EqualTours r x k := by
  intro h
  have hk' : 0 < k := by obtain ⟨a, ha⟩ := hk; omega
  have he := EqualTours.cover rotor_ne rotor_four rotor_three rotor_simple h hv.projection hk'
    (by simpa [Edge] using hn)
  exact (Nat.not_even_iff_odd.mpr hk) (cover_even he)

#print axioms six_necessary
#print axioms no_odd_walks
#print axioms no_odd_tours

end

end Petersen
