import PrefixAssignment
import PrefixParity
import TourHull

/-!
# Hamiltonian tour hull for tight prefix chains

A subtour point with tight prefix cuts is equal to a convex combination of prefix permutations.
For each symmetric real cost, one permutation with positive weight has a cost not more than the
mean.
Its parity tour has a cost not more than the cost of that permutation.
Cost separation then puts the point in the Hamiltonian tour hull for each root.
-/

namespace TightChain

open Finset FractionalCuts TSPRealTours TourHull
open scoped BigOperators

section PrefixHull

variable {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V] [OrderBot V] [OrderTop V]

private lemma exists_pos_le_weighted_mean {ι : Type*} [Fintype ι]
    {w f : ι → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    ∃ i, 0 < w i ∧ f i ≤ ∑ j, w j * f j := by
  by_contra h
  push_neg at h
  set m : ℝ := ∑ j, w j * f j
  have hex : ∃ i : ι, 0 < w i := by
    by_contra hzero
    push_neg at hzero
    have hall : ∀ i : ι, w i = 0 := fun i => le_antisymm (hzero i) (hw0 i)
    rw [sum_eq_zero fun i _ => hall i] at hw1
    norm_num at hw1
  obtain ⟨i₀, hi₀⟩ := hex
  have hle : ∀ i ∈ univ, w i * m ≤ w i * f i := by
    intro i _
    rcases lt_or_eq_of_le (hw0 i) with hpos | heq
    · exact mul_le_mul_of_nonneg_left (h i hpos).le (hw0 i)
    · rw [← heq, zero_mul, zero_mul]
  have hlt : ∑ i : ι, w i * m < ∑ i : ι, w i * f i :=
    sum_lt_sum hle ⟨i₀, mem_univ i₀, mul_lt_mul_of_pos_left (h i₀ hi₀) hi₀⟩
  have hleft : (∑ i : ι, w i * m) = m := by
    rw [← sum_mul, hw1, one_mul]
  rw [hleft] at hlt
  exact lt_irrefl m hlt

/-- For each symmetric real cost, a tight-prefix subtour point gives a tour at `r`
with a cost not more than the objective value. -/
theorem exists_prefix_tour_le_objective [Nontrivial V]
    (r : V) {x : V → V → ℝ} (hx : SubtourFeasible x)
    (ht : ∀ i : V, i ≠ ⊤ → cutWeight x (univ.filter fun j => j ≤ i) = 2)
    (c : V → V → ℝ) (hc : ∀ u v, c u v = c v u) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ objective c x := by
  obtain ⟨w, hw0, hw1, hinc, hmean⟩ := exists_prefix_assignment hx ht
  obtain ⟨σ, hσpos, hσle⟩ :=
    exists_pos_le_weighted_mean hw0 hw1 (f := fun σ => ∑ i : V, c (src i) (dst (σ i)))
  obtain ⟨l, hl, htour⟩ := prefix_parity_tour σ (hinc σ hσpos) r
  exact ⟨l, hl, (htour c hc).trans (hσle.trans_eq (hmean c hc))⟩

/-- If `3 ≤ Fintype.card V`, a subtour point with tight prefix cuts is in the
Hamiltonian tour hull for each root `r`. -/
theorem prefix_mem_tour_hull
    (hn : 3 ≤ Fintype.card V) (r : V) {x : V → V → ℝ}
    (hx : SubtourFeasible x)
    (ht : ∀ i : V, i ≠ ⊤ → cutWeight x (univ.filter fun j => j ≤ i) = 2) :
    x ∈ convexHull ℝ (TourHull.points r) := by
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact TourHull.mem_convexHull hn r hx.symm fun c hc =>
    exists_prefix_tour_le_objective r hx ht c hc

/-- Each nonempty lower set other than `univ` has cut weight two.
If `3 ≤ Fintype.card V`, the subtour point is in the Hamiltonian tour hull for each root `r`. -/
theorem lower_prefix_mem_tour_hull
    (hn : 3 ≤ Fintype.card V) (r : V) {x : V → V → ℝ}
    (hx : SubtourFeasible x)
    (ht : ∀ A : Finset V, A.Nonempty → A ≠ univ →
      (∀ a ∈ A, ∀ b, b ≤ a → b ∈ A) → cutWeight x A = 2) :
    x ∈ convexHull ℝ (TourHull.points r) := by
  refine prefix_mem_tour_hull hn r hx fun i hi => ht _ ?_ ?_ ?_
  · exact ⟨⊥, mem_filter.mpr ⟨mem_univ ⊥, bot_le⟩⟩
  · intro huniv
    have htop : (⊤ : V) ∈ univ.filter fun j => j ≤ i := huniv.symm ▸ mem_univ ⊤
    exact hi (top_unique (mem_filter.mp htop).2)
  · intro a ha b hba
    exact mem_filter.mpr ⟨mem_univ b, hba.trans (mem_filter.mp ha).2⟩

/-- If `3 ≤ Fintype.card V`, a subtour point with tight prefix cuts is in the
convex hull of tours that keep all those prefix cuts tight. -/
theorem prefix_mem_tight_tour_hull
    (hn : 3 ≤ Fintype.card V) (r : V) {x : V → V → ℝ}
    (hx : SubtourFeasible x)
    (ht : ∀ i : V, i ≠ ⊤ → cutWeight x (univ.filter fun j => j ≤ i) = 2) :
    x ∈ convexHull ℝ {y ∈ TourHull.points r |
      TourHull.Tight ((univ.erase (⊤ : V)).image fun i => univ.filter fun j => j ≤ i) y} := by
  refine TourHull.restrict_cuts r (prefix_mem_tour_hull hn r hx ht) ?_
  intro A hA _ _
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hA
  exact ht i (mem_erase.mp hi).1

end PrefixHull

#print axioms exists_prefix_tour_le_objective
#print axioms prefix_mem_tour_hull
#print axioms lower_prefix_mem_tour_hull
#print axioms prefix_mem_tight_tour_hull

end TightChain
