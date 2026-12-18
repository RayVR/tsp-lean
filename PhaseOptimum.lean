import PhaseLower
import PhaseEight
import ZeroClassTour
import DetourMetric
import PhaseWalk

/-!
# A bound for symmetric integer costs

Each vertex has an integer price at most the detour through the vertex.
For a subtour point, the permitted excess is strictly below nine halves.
For a triple projection, the permitted excess is strictly below five.
Some tour then costs at most the fractional cost.
-/

namespace FractionalCuts
open Finset CutObjectives TSPRealTours
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

theorem SubtourFeasible.short_even_perimeter [Nonempty V] (hx : SubtourFeasible x)
    (d : V → V → ℕ) (p : V → Bool)
    (hs : ∀ a b, d a b = d b a) (hd : ∀ a, d a a = 0)
    (ht : ∀ a b c, d a c ≤ d a b + d b c)
    (hp : ∀ a b, d a b % 2 = if p a = p b then 0 else 1)
    (hf : objective (fun i j => (d i j : ℝ)) x < 8) :
    ∃ a l, IsTour a l ∧
      pathCost (fun i j => (d i j : ℝ)) a l a ≤ objective (fun i j => (d i j : ℝ)) x := by
  obtain ⟨s⟩ := ‹Nonempty V›
  obtain ⟨t,ht3,htf,hdiam,hcap⟩ := hx.phase_bounds hs hd ht hp s hf
  have hw : ∃ a l, (∀ i, ∃ j ∈ a :: l, d i j = 0) ∧
      pathCost (fun i j => (d i j : ℝ)) a l a ≤ 2 * (t : ℝ) := by
    by_cases ht0 : t = 0
    · exact ⟨s,[],fun i => ⟨s,by simp, Nat.eq_zero_of_le_zero (ht0 ▸ hdiam i s)⟩,
        by simp [pathCost,hd,ht0]⟩
    refine phase_walk d p t (Nat.pos_of_ne_zero ht0) ht3 hs hd ht hp hdiam ?_
      (hx.far_pair hs hd ht hp hf)
    intro b A hA hsep
    by_cases h : 2 ≤ A.card
    · exact hcap b A hA hsep h
    omega
  obtain ⟨a,l,hcover,hl⟩ := hw
  obtain ⟨w,hw,hcost⟩ := zero_class_tour d hs hd ht a l hcover
  exact ⟨a,w,hw,hcost.trans (hl.trans htf)⟩

theorem SubtourFeasible.residual_tour (hx : SubtourFeasible x)
    (hn : 3 ≤ Fintype.card V) (c : V → V → ℤ)
    (hc : ∀ a b, c a b = c b a) (p : V → ℤ)
    (hp : ∀ i j l, i ≠ j → i ≠ l → p i ≤ c i j + c i l - c j l)
    (b : ℝ) (hlarge : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card → b ≤ cutWeight x S)
    (hf : objective (fun i j => (c i j : ℝ)) x < (∑ i, (p i : ℝ)) + 5)
    (hgap : 2 * (objective (fun i j => (c i j : ℝ)) x - ∑ i, (p i : ℝ)) < (2 + b/2) * 3) :
    ∃ a l, IsTour a l ∧
      pathCost (fun i j => (c i j : ℝ)) a l a ≤ objective (fun i j => (c i j : ℝ)) x := by
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨hs,hd,ht,z,hz⟩ := detour_metric hn c hc p hp
  have hval := detour_value hn c hc p hp hx
  let d := detourPrice c p
  have hwalk : ∃ a l, IsTour a l ∧
      pathCost (fun i j => (d i j : ℝ)) a l a ≤ objective (fun i j => (d i j : ℝ)) x := by
    by_cases h : objective (fun i j => (d i j : ℝ)) x < 8
    · exact hx.short_even_perimeter d z hs hd ht hz h
    obtain ⟨a,l,htour,hw⟩ := hx.eight_tour hs hd ht hz b hlarge
      (by rw [hval]; linarith) (by rw [hval]; linarith)
    exact ⟨a,l,htour,hw.trans (le_of_not_gt h)⟩
  obtain ⟨a,l,htour,hcost⟩ := hwalk
  unfold d at hcost
  obtain ⟨y,hy,_,hty⟩ := tour_point htour
  have he := detour_value hn c hc p hp hy
  rw [hty _ (fun i j => by rw [hs i j]),hty _ (fun i j => by rw [hc i j])] at he
  refine ⟨a,l,htour,?_⟩
  linarith

/-- The threshold is sharp for arbitrary subtour points. -/
theorem SubtourFeasible.small_residual (hx : SubtourFeasible x)
    (hn : 3 ≤ Fintype.card V) (c : V → V → ℤ)
    (hc : ∀ a b, c a b = c b a) (p : V → ℤ)
    (hp : ∀ i j l, i ≠ j → i ≠ l → p i ≤ c i j + c i l - c j l)
    (hf : objective (fun i j => (c i j : ℝ)) x < (∑ i, (p i : ℝ)) + 9 / 2) :
    ∃ a l, IsTour a l ∧
      pathCost (fun i j => (c i j : ℝ)) a l a ≤ objective (fun i j => (c i j : ℝ)) x := by
  refine hx.residual_tour hn c hc p hp 2 ?_ (by linarith) (by linarith)
  intro S hS hC
  exact hx.subtour S (card_pos.mp (by omega)) (fun h => by simp [h] at hC)

/-- The stronger cut bounds increase the allowed excess. -/
theorem TripleWeights.small_residual {U : V → V → V → ℝ} (hu : TripleWeights U)
    (hn : 3 ≤ Fintype.card V) (c : V → V → ℤ)
    (hc : ∀ a b, c a b = c b a) (p : V → ℤ)
    (hp : ∀ i j l, i ≠ j → i ≠ l → p i ≤ c i j + c i l - c j l)
    (hf : objective (fun i j => (c i j : ℝ)) (used U) < (∑ i, (p i : ℝ)) + 5) :
    ∃ a l, IsTour a l ∧
      pathCost (fun i j => (c i j : ℝ)) a l a ≤ objective (fun i j => (c i j : ℝ)) (used U) := by
  refine hu.feasible.residual_tour hn c hc p hp (8/3) ?_ hf (by linarith)
  intro S hS hC
  have h := hu.cut_slack S ⟨hS,hC⟩
  unfold HalfCuts.slack at h
  linarith

#print axioms SubtourFeasible.short_even_perimeter
#print axioms SubtourFeasible.small_residual
#print axioms TripleWeights.small_residual
end
end FractionalCuts
