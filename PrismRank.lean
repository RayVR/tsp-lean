import PrismMoments
import PrismPrice
import PrismAttainment

namespace PrismRank
open Finset LiftedSubtour FractionalCuts PrismForest TSPRealTours
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- For an odd number of columns, `(p-3)/2` is the last level with the fractional optimum.
Level `p-1` gives the full tour cost. -/
theorem levels (ho : Odd (Fintype.card I)) (hn : 3 ≤ Fintype.card I) (d : ℕ) :
    let p := Fintype.card I
    let value := fun m : Finset (V I × V I) → ℝ =>
      objective CombGap.cost (fun u v => m {(u,v)})
    (∀ m, Signed d m → 4 * (p : ℝ) ≤ value m) ∧
    ((∃ m, Signed d m ∧ value m = 4 * (p : ℝ)) ↔ 2*d+3 ≤ p) ∧
    (∃ m, Signed d m ∧ value m = 4 * (p : ℝ) + 1) ∧
    (p-1 ≤ d → ∀ m, Signed d m → 4 * (p : ℝ) + 1 ≤ value m) ∧
    (∃ (r : V I) (l : List (V I)), IsTour r l ∧
      pathCost CombGap.cost r l r = 4 * (p : ℝ) + 1 ∧
      ∀ (a : V I) s, IsTour a s → pathCost CombGap.cost r l r ≤ pathCost CombGap.cost a s a) := by
  intro p value
  letI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨fun m h => CombGap.lp_lower h.projection,?_,
    PrismAttainment.signed_objective_at_bound ho hn d,?_,?_⟩
  · constructor
    · rintro ⟨m,h,he⟩
      exact (signed_threshold ho d).mp ⟨m,h,he.le⟩
    · intro h
      exact ⟨moment,signed_optimum h⟩
  · intro hd m h
    obtain ⟨k,hk⟩ := ho
    have h' : Signed (2*k) m := h.mono (by unfold p at hd; omega)
    exact PrismPrice.objective_ge m k hk h'.normalized h'.tests
  · obtain ⟨r,l,ht,he⟩ := PrismAttainment.exists_tour_at_bound ho hn
    exact ⟨r,l,ht,he,fun _ _ hs => he.trans_le (CombGap.tour_lower ho hs)⟩

#print axioms levels
end PrismRank
