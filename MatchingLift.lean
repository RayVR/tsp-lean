import InvariantPSD
import MatchingInvariant
import EventMoments
import DetourTransfer
import DetourFeasible

/-!
A matching moment gives a prism moment on three columns for each matching vertex.
The two detour segments maintain all cut constraints after each square test.
-/

namespace MatchingLift
open Finset OddConditioning Localizing PrismDetour EventMoments
open DetourTransfer TSPRealTours TourDecomposition SubtourSquares FractionalCuts

variable {I : Type} [Fintype I]

/-- On an odd clique the matching matrix is positive semidefinite through order `k / 4`. -/
theorem matching_psd [DecidableEq I] {k r : ℕ} (hcard : Fintype.card I = 2*k+1)
    (hr : 4*r ≤ k) : PSD r (tightMoment (I := I) k) :=
  InvariantPSD.psd_of_restricted r (tightMoment k) (tightMoment_perm k)
    (MatchingInvariant.invariant_psd hcard hr (tightMoment_nonneg k)
      (tightMoment_invalid k) (tightMoment_swap k) (tightMoment_row hcard)
      (tightMoment_perm k))

/-- A permutation with a single orbit gives the order of the base columns. -/
theorem connected_order [DecidableEq I] [Nonempty I] : ∃ σ : Equiv.Perm I, Connected σ := by
  let L := (univ : Finset I).toList
  have h : ∀ i : I, i ∈ L := by simp [L]
  have hd : L.Nodup := nodup_toList _
  cases he : L with
  | nil => obtain ⟨i⟩ := ‹Nonempty I›; simpa [he] using h i
  | cons i l =>
    rw [he,List.nodup_cons] at hd
    have ht : IsTour i l := ⟨hd.2,hd.1,by simpa [he] using h⟩
    obtain ⟨σ,_,hc,_⟩ := exists_perm_of_isTour i l ht
    exact ⟨σ,hc⟩

variable [LinearOrder I]

/-- The detour moment satisfies all square tests on the tour and all its cuts. -/
theorem detour_sos {k d : ℕ} (hcard : Fintype.card I = 2*k+1) (hd : 4*(d+1) ≤ k)
    (σ : Equiv.Perm I) (hc : Connected σ) :
    let M := eventMoment (event σ) (tightMoment k)
    SubtourSOS d M ∧ objective CombGap.cost (fun u v => M {(u,v)}) = 12 * (Fintype.card I : ℝ) := by
  intro M
  have hm := matching_psd hcard hd
  letI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have he : ∀ f, ∀ x ∈ event σ f, ∀ z ∈ event σ f, x ≠ z → ∀ P : Finset (I × I),
      tightMoment (I := I) k (insert x (insert z P)) = 0 := by
    intro f x hx z hz hxz P
    exact tightMoment_invalid _ _ (event_not_isMatching σ f hx hz hxz P)
  have hM : M ∅ = 1 := (eventMoment_empty _ _).trans (tightMoment_normalized k)
  exact subtourSOS_and_value (by omega : 2*d < k) σ (tightMoment k) hm
    (tightMoment_swap k) (tightMoment_loop k) (tightMoment_row hcard) M hM
    (psd_eventMoment _ _ he _ hm) (quadratic_reduction _ _ he d) (fractional σ hc)

/-- The odd prism admits a full subtour moment at the fractional optimum. -/
theorem exists_sos {k d : ℕ} (hcard : Fintype.card I = 2*k+1) (hd : 4*(d+1) ≤ k) :
    ∃ M : Finset (City I × City I) → ℝ,
      SubtourSOS d M ∧
      objective CombGap.cost (fun u v => M {(u,v)}) = 4 * (Fintype.card (Col I) : ℝ) := by
  letI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨σ,hc⟩ := connected_order (I := I)
  obtain ⟨h,v⟩ := detour_sos hcard hd σ hc
  refine ⟨_,h,v.trans ?_⟩
  simp [Col]
  ring

#print axioms matching_psd
#print axioms detour_sos
#print axioms exists_sos
end MatchingLift
