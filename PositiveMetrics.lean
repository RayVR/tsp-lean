import PositiveObstruction
import TightTriangle
import CombPieces

/-!
# Positive tight triangular costs

At each size, normalize the costs. If two cities have zero distance, remove one.
Apply the bound to the smaller set and add the city again.
-/

namespace FractionalCuts

open Finset TSPRealTours

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- On two cities the tour has exactly the cost of the subtour point. -/
theorem two_city_tour (hn : Fintype.card V = 2)
    (r : V) {x : V → V → ℝ} (hx : SubtourFeasible x)
    (c : V → V → ℝ) (hs : ∀ i j, c i j = c j i) :
    ∃ l, IsTour r l ∧ pathCost c r l r = objective c x := by
  have hsize : (univ.erase r).card = 1 := by
    rw [card_erase_of_mem (mem_univ r), card_univ, hn]
  obtain ⟨a, ha⟩ := card_eq_one.mp hsize
  have har : a ≠ r := (mem_erase.mp (ha.symm ▸ mem_singleton_self a)).1
  have hu : (univ : Finset V) = {r, a} := by
    rw [← ha, insert_erase (mem_univ r)]
  refine ⟨[a], ⟨by simp, by simp [har.symm], ?_⟩, ?_⟩
  · intro v
    have hv : v ∈ ({r, a} : Finset V) := hu ▸ mem_univ v
    simpa using hv
  have hrow := hx.row_sum r
  rw [hu, sum_pair har.symm, hx.diag_zero, zero_add] at hrow
  unfold objective
  rw [hu, sum_pair har.symm, sum_pair har.symm, sum_pair har.symm]
  simp only [pathCost, hx.diag_zero, hx.symm a r, hs a r, hrow]
  ring

/-- For at most `n` cities, the four-thirds bound on positive tight triangular
metrics suffices for all symmetric pseudometrics. -/
theorem four_thirds_iff_positive_tight (n : ℕ) :
    (∀ (W : Type) [Fintype W] [DecidableEq W], 2 ≤ Fintype.card W → Fintype.card W ≤ n →
      ∀ (r : W) (x : W → W → ℝ), SubtourFeasible x →
      ∀ c : W → W → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j k, c i k ≤ c i j + c j k) →
      ∃ l, IsTour r l ∧ pathCost c r l r ≤ (4 / 3 : ℝ) * objective c x) ↔
    (∀ (W : Type) [Fintype W] [DecidableEq W], 3 ≤ Fintype.card W → Fintype.card W ≤ n →
      ∀ (r : W) (x : W → W → ℝ), SubtourFeasible x →
      ∀ c : W → W → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j k, c i k ≤ c i j + c j k) → (∀ i j, i ≠ j → 0 < c i j) →
      (∀ v, ∃ a b, a ≠ v ∧ b ≠ v ∧ a ≠ b ∧ c v a + c v b = c a b) →
      ∃ l, IsTour r l ∧ pathCost c r l r ≤ (4 / 3 : ℝ) * objective c x) := by
  constructor
  · intro h W _ _ hlo hhi r x hx c hs hd ht _ _
    exact h W (by omega) hhi r x hx c hs hd ht
  intro h V _ _ hlo hhi r x hx
  induction n generalizing V with
  | zero => omega
  | succ n ih =>
    by_cases htiny : Fintype.card V = 2
    · intro c hs hd ht
      obtain ⟨l, hl, heq⟩ := two_city_tour htiny r hx c hs
      have hnonneg (i j : V) : 0 ≤ c i j := by
        have htri := ht i j i
        rw [hd, hs j i] at htri
        linarith
      exact ⟨l, hl, by linarith [objective_nonneg_of_entries hx hnonneg]⟩
    have hn : 3 ≤ Fintype.card V := by omega
    apply (four_thirds_iff_tight_triangle hn r hx).mpr
    intro c hs hd ht htight
    by_contra! hgap
    have hpos := positive_of_smaller_four_thirds hn r hx
      (fun W _ _ hlo' hlt => ih (fun U _ _ ha hb => h U ha (by omega)) W hlo' (by omega))
      c hs hd ht hgap
    obtain ⟨l, hl, hle⟩ := h V hn hhi r x hx c hs hd ht hpos htight
    exact not_lt_of_ge hle (hgap l hl)

#print axioms four_thirds_iff_positive_tight

end

end FractionalCuts
