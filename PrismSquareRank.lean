import PrismSeparation
import PrismSquarePrice
import PrismViolations
import SquareError

namespace PrismSquares

open Finset PrismForest PrismPrice SubtourSquares FractionalCuts LiftedSubtour TourHull
open PrismMatching PrismSquarePrice PrismViolations MatchingFactorial

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- On the tight face the square bound is one unit above the LP bound. -/
theorem tight_lower {d k : ℕ} {m : Finset (V I × V I) → ℝ}
    (h : SubtourSOS d m) (hk : Fintype.card I = 2*k+1) (hk1 : 1 ≤ k)
    (hd : 1 ≤ d) (hdeg : k+1 ≤ 2*(d+1))
    (hvert : ∀ i : I, m {((i,true),(i,false))} = 1) :
    4 * (Fintype.card I : ℝ) + 1 ≤ objective CombGap.cost (fun u v => m {(u,v)}) := by
  apply sos_tight_objective_ge h hk (by omega) hvert
  rw [← mul_one (k : ℝ),← h.norm]
  apply independent_count_le h.psd hk1 (by omega) hdeg
  intro B hB
  exact exists_pair_moment_zero h hd hk hvert (mem_powersetCard.mp hB).1 (mem_powersetCard.mp hB).2

/-- Without tightness, the top-edge bound loses at most a multiple of the total vertical defect. -/
theorem top_count_le {d k : ℕ} {m : Finset (V I × V I) → ℝ}
    (h : SubtourSOS d m) (hk : Fintype.card I = 2*k+1) (hk1 : 1 ≤ k)
    (hd : 2 ≤ d) (hdeg : k+1 ≤ 2*d) :
    (∑ e ∈ topEdges (I := I), m {e}) ≤ (k : ℝ) +
      errorPrice k (topEdges (I := I)).card * vertGapSum (baseProj m) := by
  have hp := polynomial_nonneg h.psd (topEdges (I := I)) (MatchingPolynomial.P_nonneg hk1)
    (MatchingPolynomial.P_degree (by omega : k+1 ≤ 2*(d+1)))
  have hv := vertGapSum_nonneg (baseProj m) h.signed.base
  rw [← mul_one (k : ℝ),← h.norm]
  refine bound_of_small_moments hp hv ?_ ?_
  · intro B hB
    exact top_moment_abs_le_vertGapSum h hd hk hB (Subset.refl _) ((mem_powersetCard.mp hB).2.trans_le hdeg)
  · intro hodd e _ B hB
    obtain ⟨j,hj⟩ := Nat.not_odd_iff_even.mp hodd
    have hc := (mem_powersetCard.mp hB).2
    exact top_moment_abs_le_vertGapSum h hd hk hB (subset_insert _ _)
      ((card_insert_le _ _).trans (by omega))

/-- An explicit column price gives an exact square bound without additional cut constraints.
Each optimal projection is on the tight column face. -/
theorem square_optimum {d k : ℕ} (hk : Fintype.card I = 2*k+1) (hk1 : 1 ≤ k)
    (hd : 2 ≤ d) (hdeg : k+1 ≤ 2*d)
    {P : ℝ} (hP : errorPrice k (topEdges (I := I)).card ≤ P) :
    let c := PairCyclePrice.cost (OddPrice.columns (I := I)) P
    let v := 4 * (Fintype.card I : ℝ) + 1 + 2 * P * Fintype.card I
    (∀ x ∈ SubtourSquares.projection d ∅, v ≤ objective c x ∧
      (objective c x = v → Tight OddPrice.columns x)) ∧
    ∃ x ∈ SubtourSquares.projection d ∅, objective c x = v := by
  intro c v
  constructor
  · rintro x ⟨_,m,h,rfl⟩
    have hP0 := (errorPrice_nonneg _ _).trans hP
    obtain ⟨hl,he⟩ := sos_objective_ge_of_top_count h hk (by omega) hP0 hP (top_count_le h hk hk1 hd hdeg)
    exact ⟨hl,fun hopt => (he hopt).2⟩
  · obtain ⟨x,hx,he⟩ := tour_point hk hk1 P d
    exact ⟨x,⟨by simp [Tight],hx.2⟩,by simpa [c,v,OddPrice.value] using he⟩

/-- At the same index, the signed optimum is one unit below the square optimum. -/
theorem full_gap {d k : ℕ} (hk : Fintype.card I = 2*k+1)
    (hd : 2 ≤ d) (hdeg : k+1 ≤ 2*d) (hlo : d < k)
    {P : ℝ} (hP : errorPrice k (topEdges (I := I)).card ≤ P) :
    let c := PairCyclePrice.cost (OddPrice.columns (I := I)) P
    let v := 4 * (Fintype.card I : ℝ) + 2 * P * Fintype.card I
    (∀ m : Finset (V I × V I) → ℝ, Signed d m →
      v ≤ objective c (fun u w => m {(u,w)})) ∧
    (∃ m : Finset (V I × V I) → ℝ, Signed d m ∧ objective c (fun u w => m {(u,w)}) = v) ∧
    (∀ x ∈ SubtourSquares.projection d ∅, v+1 ≤ objective c x) ∧
    ∃ x ∈ SubtourSquares.projection d ∅, objective c x = v+1 := by
  intro c v
  obtain ⟨_,_,hsep⟩ := uniform_separation hk (by omega) hlo
  obtain ⟨hs,hatt,_⟩ := hsep P ((errorPrice_nonneg _ _).trans hP)
  obtain ⟨hb,x,hx,hobj⟩ := square_optimum hk (by omega) hd hdeg hP
  have he : v+1 = 4 * (Fintype.card I : ℝ) + 1 + 2 * P * Fintype.card I := by
    dsimp [v]
    ring
  exact ⟨hs,hatt,fun y hy => he.trans_le (hb y hy).1,x,hx,hobj.trans he.symm⟩

#print axioms tight_lower
#print axioms top_count_le
#print axioms square_optimum
#print axioms full_gap
end PrismSquares
