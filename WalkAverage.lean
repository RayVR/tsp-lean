import ParityCharacter
import AverageRepair

/-!
# Tour budget from a weighted family of even sets

A weighted family of connected even sets gives one tour.
The reserve budget gives a second tour.
Select the tour with the smaller cost.
That cost is equal to or less than the `4 / 3 * b` budget.
-/

namespace RailBridge.Uniform

open Finset TSPRealTours

/-- Give a `4 / 3 * b` tour budget from a weighted family of connected even sets
and a reserve budget. -/
theorem walk_average {V E I : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    [Fintype E] [DecidableEq E] [Fintype I] (r : V) (g : E → V × V)
    (X : I → Finset E) (hc : ∀ i, Connected g (X i)) (he : ∀ i, EvenState g (X i))
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (a b : E → ℝ)
    (ht : TourBudget g r (fun e => a e / 2))
    (hprice : ∀ e, Use p X e + a e ≤ 4 * b e) :
    TourBudget g r (fun e => 4 / 3 * b e) := by
  intro c hsym hdiag hnonneg htri
  let w : E → ℝ := fun e => c (g e).1 (g e).2
  have hsum :
      (∑ e, Use p X e * w e) + 2 * (∑ e, a e / 2 * w e) ≤
        3 * ∑ e, 4 / 3 * b e * w e := by
    calc
      (∑ e, Use p X e * w e) + 2 * (∑ e, a e / 2 * w e)
          = ∑ e, (Use p X e + a e) * w e := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun e _ => by ring
      _ ≤ ∑ e, (4 * b e) * w e :=
        sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hprice e) (hnonneg _ _)
      _ = 3 * ∑ e, 4 / 3 * b e * w e := by
        rw [mul_sum]
        exact sum_congr rfl fun e _ => by ring
  obtain ⟨l₁, hl₁, hcost₁⟩ := ht c hsym hdiag hnonneg htri
  change pathCost c r l₁ r ≤ ∑ e, a e / 2 * w e at hcost₁
  obtain ⟨i, hi⟩ := AverageRepair.exists_le_weighted_average hp h1
    (f := fun j => ∑ e ∈ X j, w e)
  obtain ⟨l₂, hl₂, hcost₂⟩ :=
    parity_completion_tour (F := ∅) r (he i) (by simpa only [union_empty] using hc i)
  have hcost₂' : pathCost c r l₂ r ≤ ∑ e, Use p X e * w e := by
    have htour := hcost₂ c hsym hdiag htri
    simp only [sum_empty, mul_zero, add_zero] at htour
    rw [use_price]
    exact htour.trans hi
  by_cases hle : pathCost c r l₁ r ≤ pathCost c r l₂ r
  · exact ⟨l₁, hl₁, by change pathCost c r l₁ r ≤ ∑ e, 4 / 3 * b e * w e; linarith⟩
  · exact ⟨l₂, hl₂, by change pathCost c r l₂ r ≤ ∑ e, 4 / 3 * b e * w e; linarith⟩

#print axioms walk_average

end RailBridge.Uniform
