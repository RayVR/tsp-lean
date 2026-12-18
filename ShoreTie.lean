import CutTie
import MinimalShore
import ExtremeHull
import MarkerTours

/-!
# Tour hull tests at tight shores

The cut weight of a tight shore is four or less.
A new cost preserves strict separation.
Two optimal tours have different counts at that shore.
-/

namespace FractionalCuts
open Finset HalfCuts TourHull
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

/-- The internal triple mass gives a lower bound for the internal edge sum. -/
theorem TripleWeights.tight_shore_cut_le_four (hu : TripleWeights U) {S : Finset V}
    (ht : tripleMass U S = 2 * ((S.card : ℝ) - 2)) :
    cutWeight (used U) S ≤ 4 := by
  have h : tripleMass U S ≤ crossWeight (used U) S S :=
    sum_le_sum fun i _ => sum_le_sum fun j _ =>
      sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun k _ _ => hu.nonneg i j k)
  rw [cutWeight_eq_two_mul_card_sub hu.degree]
  linarith

/-- For each extreme point select one smallest tight shore.
It suffices to test integer costs with two optimal tours of different cut weights there. -/
theorem triple_hull_iff_tied_minima (r : V) (hn : 5 ≤ Fintype.card V) :
    (∀ U, TripleWeights U → used U ∈ convexHull ℝ (points r)) ↔
    ∀ U ∈ Set.extremePoints ℝ {T : V → V → V → ℝ | TripleWeights T},
      ∃ S, IsMinimalTightShore U S ∧
        ∀ d : V → V → ℤ, (∀ i j, d i j = d j i) → (∀ i, d i i = 0) →
          ∀ u ∈ points r, ∀ v ∈ points r, cutWeight u S = 2 → 4 ≤ cutWeight v S →
          let D := fun i j => (d i j : ℝ)
          objective D u = objective D v → (∀ z ∈ points r, objective D u ≤ objective D z) →
            objective D u ≤ objective D (used U) := by
  constructor
  · intro h U he
    obtain ⟨S, hs⟩ := exists_minimal_tight_shore hn he
    refine ⟨S, hs, ?_⟩
    intro d hd _ u _ v _ _ _ D _ hmin
    have hD (i j) : D i j = D j i := by simp [D, hd i j]
    obtain ⟨l, hl, hc⟩ := tour_at_most_average (h U he.1) D hD
    obtain ⟨z, hz, ho⟩ := mem_of_tour (by omega) hl
    rw [← ho D hD] at hc
    exact (hmin z hz).trans hc
  intro h
  apply extreme_triples_suffice r
  intro U he
  have hu : TripleWeights U := he.1
  obtain ⟨S, hs, htest⟩ := h U he
  have hlarge : large S := ⟨le_trans (by decide : 2 ≤ 3) hs.1, hs.2.1⟩
  by_contra hf
  obtain ⟨d, hd, hd0, u, hu', v, hv, h2, h4, hcost, hmin, hgap⟩ :=
    separating_cut_tie r hu.feasible S hlarge (hu.tight_shore_cut_le_four hs.2.2.1) hf
  exact not_le_of_gt hgap (htest d hd hd0 u hu' v hv h2 h4 hcost hmin)

/-- For a triple with two tight shores, the two tours can have weights
in the ratio two to one or five to one. Each cost can give a different pair of tours. -/
theorem TripleWeights.hull_iff_two_tours (hu : TripleWeights U) (r : V)
    {S : Finset V} (hs : S.card = 3) (hc : 2 ≤ Sᶜ.card)
    (ht : tripleMass U S = 2 * ((S.card : ℝ) - 2))
    (htc : tripleMass U Sᶜ = 2 * ((Sᶜ.card : ℝ) - 2)) :
    used U ∈ convexHull ℝ (points r) ↔
    ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) →
      ∃ u ∈ points r, ∃ v ∈ points r, cutWeight u S = 2 ∧
        ((cutWeight v S = 4 ∧ 2 * objective c u + objective c v ≤ 3 * objective c (used U)) ∨
         (cutWeight v S = 6 ∧ 5 * objective c u + objective c v ≤ 6 * objective c (used U))) := by
  have hl : large S := ⟨by omega, hc⟩
  constructor
  · intro h c hsym
    obtain ⟨u, hu', v, hv, h2, h4, hpair⟩ := pair_at_average h hu.symmetric hl c hsym
    rw [tight_shores_cut hu S ht htc] at hpair
    have h6 : cutWeight v S ≤ 6 := by
      have hnonneg : 0 ≤ crossWeight v S S :=
        sum_nonneg fun i _ => sum_nonneg fun j _ => hv.1.nonneg i j
      rw [cutWeight_eq_two_mul_card_sub hv.1.row_sum, hs]
      norm_num
      linarith
    obtain ⟨k, _, hk⟩ := point_cut_even hv hl
    have hlo : 2 ≤ k := by exact_mod_cast (show (2 : ℝ) ≤ k by linarith)
    have hhi : k ≤ 3 := by exact_mod_cast (show (k : ℝ) ≤ 3 by linarith)
    refine ⟨u, hu', v, hv, h2, ?_⟩
    rcases (show k = 2 ∨ k = 3 by omega) with rfl | rfl
    · left
      norm_num at hk
      rw [hk] at hpair
      exact ⟨hk, by linarith⟩
    · right
      norm_num at hk
      rw [hk] at hpair
      exact ⟨hk, by linarith⟩
  intro h
  apply TourHull.mem_convexHull (by rw [← card_add_card_compl S]; omega) r hu.symmetric
  intro c hsym
  obtain ⟨u, hU, v, hV, _, hpair⟩ := h c hsym
  by_cases he : objective c u ≤ objective c (used U)
  · obtain ⟨l, hl, ho⟩ := hU.2.2
    exact ⟨l, hl, (ho c hsym).symm.trans_le he⟩
  obtain ⟨l, hl, ho⟩ := hV.2.2
  refine ⟨l, hl, (ho c hsym).symm.trans_le ?_⟩
  rcases hpair with h | h <;> linarith [h.2]

#print axioms TripleWeights.tight_shore_cut_le_four
#print axioms triple_hull_iff_tied_minima
#print axioms TripleWeights.hull_iff_two_tours

end
end FractionalCuts
