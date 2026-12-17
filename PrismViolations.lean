import PrismMatching

namespace PrismViolations
open Finset Localizing SubtourSquares PrismSigned PrismPrice PrismMatching

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- Each set of too many top edges requires a missing vertical edge.
The total vertical defect bounds the moment with or without more factors. -/
theorem top_moment_abs_le_vertGapSum {d k : ℕ} {m : Finset (P I × P I) → ℝ}
    (h : SubtourSOS d m) (hd : 2 ≤ d) (hcard : Fintype.card I = 2*k+1)
    {B S : Finset (P I × P I)} (hB : B ∈ (topEdges (I := I)).powersetCard (k+1))
    (hBS : B ⊆ S) (hS : S.card ≤ 2*d) :
    |m S| ≤ vertGapSum (baseProj m) := by
  obtain ⟨hBsub,hBcard⟩ := mem_powersetCard.mp hB
  obtain ⟨e,he,f,hf,hne,hconflict⟩ := exists_conflicting hcard hBsub hBcard
  obtain ⟨i,htriple⟩ := conflicting_with_vertical_zero
    h hd (hBsub he) (hBsub hf) hne hconflict
  let v : P I × P I := ((i,true),(i,false))
  have hzero : m (insert v S) = 0 := by
    apply h.psd.zero_superset (A := {e,f,v}) _ htriple
    · exact insert_subset (mem_insert_of_mem (hBS he))
        (insert_subset (mem_insert_of_mem (hBS hf)) (singleton_subset_iff.mpr (mem_insert_self _ _)))
    · exact (card_insert_le _ _).trans (by omega)
    · exact (card_insert_le _ _).trans ((Nat.add_le_add_right
        (card_insert_le f {v}) 1).trans (by simp; omega))
  have hslack := vertical_slack h i hS
  rw [show m (insert ((i,true),(i,false)) S) = 0 from hzero,sub_zero] at hslack
  exact hslack

#print axioms top_moment_abs_le_vertGapSum
end PrismViolations
