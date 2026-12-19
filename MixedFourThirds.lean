import MixedBudget
import MixedConnected
import MixedSelection
import MixedSocket
import MixedHalves
import SquareInitial
import MetricWalkBudget

/-!
# The four-thirds bound for disjoint half-weight triangles and squares

The same list of walks gives the bound for all symmetric metrics.
The paths of unit edges can have all lengths.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I T V : Type} {v : I × Bool × Bool → V} {t : T × Fin 3 → V}
    {x : V → V → ℝ} [Fintype V] [DecidableEq V]

open RailBridge.Subdivision TSPRealTours

theorem Frame.exact_walks_of_half (h : Frame v x) (hn : 3 ≤ Fintype.card V)
    (hc : ChordLift.Covered x) (hh : ∀ u w, 0 < x u w → x u w < 1 → x u w = 1/2) :
    ∃ k : ℕ, 0 < k ∧ ∃ f : Fin (3*k) → V → V → ℕ,
      (∀ j u w, f j u w = f j w u) ∧
      (∀ j g, PathSubtour.Nonconstant g → 2 ≤ railCut (f j) g ∧ Even (railCut (f j) g)) ∧
      ∀ u w, ((∑ j, f j u w : ℕ) : ℝ) = 4 * k * x u w := by
  obtain ⟨k,hk,hw⟩ := hc.budget
  refine ⟨k,hk,(walk_budget_iff_exact hk h.feasible ?_).mp hw⟩
  intro u w
  by_cases hu : 1 ≤ x u w
  · exact ⟨4*k,by rw [h.unit_value hn hu]; push_cast; ring⟩
  by_cases hz : x u w = 0
  · exact ⟨0,by simp [hz]⟩
  have hp := lt_of_le_of_ne (h.feasible.nonneg u w) (Ne.symm hz)
  have half := hh u w hp (lt_of_not_ge hu)
  exact ⟨2*k,by rw [half]; push_cast; ring⟩

variable [Fintype I] [Fintype T]

theorem Mixed.covered (h : Mixed v t x) (hn : 3 ≤ Fintype.card V) :
    ChordLift.Covered x := by
  classical
  apply h.covered_of_rigid hn
  intro K _ w y h' hr
  have hp (i) (hi : Pinned w y i) : ∃ d, Terminal w t y i d := by
    obtain ⟨f,hf,hi,hz⟩ := hi
    obtain ⟨d,hd⟩ := (shift_cases _).resolve_left hi
    exact ⟨d,h'.terminal_cut hn hf hd hz⟩
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  obtain ⟨a,L,_,ht⟩ := h'.mixed_selection u hr hp
  obtain ⟨J,_,_,D,M,hw⟩ := h'.initial_law hn a
  obtain ⟨J',_,_,E,N,he,ha⟩ := hw.tune_all L h'.toFrame (L.coupling h' hn ht)
  exact he.mixed_cover h' hn L ha (fun j z =>
    L.mixed_connected h' hn ht (he.valid j) z (fun i hi => (ha i hi).aligned j))

theorem Mixed.walk_budget (h : Mixed v t x) (hn : 3 ≤ Fintype.card V) :
    ∃ k : ℕ, 0 < k ∧ WalkBudget x k :=
  (h.covered hn).budget

theorem Mixed.exact_walks (h : Mixed v t x) (hn : 3 ≤ Fintype.card V) :
    ∃ k : ℕ, 0 < k ∧ ∃ f : Fin (3*k) → V → V → ℕ,
      (∀ j u w, f j u w = f j w u) ∧
      (∀ j g, PathSubtour.Nonconstant g → 2 ≤ railCut (f j) g ∧ Even (railCut (f j) g)) ∧
      ∀ u w, ((∑ j, f j u w : ℕ) : ℝ) = 4 * k * x u w :=
  h.exact_walks_of_half hn (h.covered hn) (fun _ _ => h.frac_eq)

theorem Mixed.tours (h : Mixed v t x) (hn : 3 ≤ Fintype.card V) (r : V) :
    ∃ k : ℕ, 0 < k ∧ EqualTours r x k := by
  obtain ⟨k,hk,hw⟩ := h.walk_budget hn
  exact ⟨k,hk,hw.equalTours hn r hk⟩

theorem Mixed.four_thirds (h : Mixed v t x) (hn : 3 ≤ Fintype.card V) (r : V)
    (c : V → V → ℝ) (hc : ∀ u w, c u w = c w u) (hz : ∀ u, c u u = 0)
    (ht : ∀ u w z, c u z ≤ c u w + c w z) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4 / 3 * objective c x := by
  obtain ⟨k,hk,hw⟩ := h.walk_budget hn
  exact hw.metric hn r hk c hc hz ht

#print axioms Frame.exact_walks_of_half
#print axioms Mixed.covered
#print axioms Mixed.walk_budget
#print axioms Mixed.exact_walks
#print axioms Mixed.tours
#print axioms Mixed.four_thirds

end
end SquareAxes
