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

/-- On a clique with `2*k+1` vertices the matching matrix is PSD through order `k/2`. -/
theorem matching_psd [DecidableEq I] {k r : ℕ} (hcard : Fintype.card I = 2*k+1)
    (hr : 2*r ≤ k) : PSD r (tightMoment (I := I) k) := by
  refine InvariantPSD.psd_of_restricted r (tightMoment k) (tightMoment_perm k) ?_
  intro T _ S y hS A hA hfix
  apply MatchingInvariant.invariant_psd_of_card_le hcard hr A (hA.trans hr) T S y hS
  intro σ hσ U _
  have hinv (a) (ha : a ∈ A) : σ.symm a = a := σ.symm_apply_eq.mpr (hσ a ha).symm
  rw [show (∑ i, y i * tightMoment k (S i ∪ U)) = ∑ i, y i * tightMoment k (U ∪ S i) by
    exact sum_congr rfl fun i _ => by rw [union_comm]]
  rw [← hfix σ.symm hinv U]
  refine sum_congr rfl fun i _ => ?_
  have he := tightMoment_perm k σ (U.image (σ.symm.prodCongr σ.symm) ∪ S i)
  rw [image_union,image_image] at he
  have hid : (σ.prodCongr σ) ∘ (σ.symm.prodCongr σ.symm) = id := by
    funext x
    cases x
    simp
  rw [hid,image_id] at he
  rw [union_comm]
  exact congrArg (y i * ·) he

/-- The exact order threshold for matching moments with all lifted degree equations. -/
theorem matching_threshold [DecidableEq I] {k r : ℕ} (hcard : Fintype.card I = 2*k+1)
    (hk : 1 ≤ k) (hr : 2 ≤ r) :
    (∃ m : Finset (I × I) → ℝ, m ∅ = 1 ∧ PSD r m ∧
      (∀ S : Finset (I × I), S.card < 2*r → ∀ u v, m (insert (u,v) S) = m (insert (v,u) S)) ∧
      (∀ S : Finset (I × I), S.card < 2*r → ∀ u, m (insert (u,u) S) = 0) ∧
      (∀ S : Finset (I × I), S.card < 2*r → ∀ u, ∑ v, m (insert (u,v) S) = m S)) ↔ 2*r ≤ k := by
  constructor
  · rintro ⟨m,hm,hmpsd,hs,hz,hrow⟩
    by_contra hlt
    exact odd_psd_infeasible hcard hk hr (by omega) hm hmpsd
      (fun S hS => hs S (by omega)) (fun S hS => hz S (by omega))
      (fun S hS => hrow S (by omega))
  · intro h
    exact ⟨tightMoment k,tightMoment_normalized k,matching_psd hcard h,
      fun S _ => tightMoment_swap k S,fun S _ => tightMoment_loop k S,
      fun S hS => tightMoment_row hcard S (by omega)⟩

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
theorem detour_sos {k d : ℕ} (hcard : Fintype.card I = 2*k+1) (hd : 2*(d+1) ≤ k)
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
theorem exists_sos {k d : ℕ} (hcard : Fintype.card I = 2*k+1) (hd : 2*(d+1) ≤ k) :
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
#print axioms matching_threshold
#print axioms detour_sos
#print axioms exists_sos
end MatchingLift
