import SplitPoint
import InsertDuplicate
import RelabelPoint

/-!
# Positivity of a smallest metric obstruction

A smallest counterexample has no zero distance between distinct cities.
Deleting one endpoint of a zero edge gives a smaller subtour point. A tour
of the smaller instance extends through the deleted duplicate city.
-/

namespace FractionalCuts

open Finset TSPRealTours

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A pseudometric counterexample is positive if the bound holds for all smaller instances. -/
theorem positive_of_smaller_four_thirds
    (hn : 3 ≤ Fintype.card V) (r : V) {x : V → V → ℝ}
    (hx : SubtourFeasible x)
    (hsmall : ∀ (W : Type) [Fintype W] [DecidableEq W],
      2 ≤ Fintype.card W → Fintype.card W < Fintype.card V →
      ∀ (s : W) (z : W → W → ℝ), SubtourFeasible z →
      ∀ d : W → W → ℝ, (∀ i j, d i j = d j i) → (∀ i, d i i = 0) →
      (∀ i j k, d i k ≤ d i j + d j k) →
      ∃ l, IsTour s l ∧ pathCost d s l s ≤ (4 / 3 : ℝ) * objective d z)
    (c : V → V → ℝ) (hs : ∀ i j, c i j = c j i)
    (hd : ∀ i, c i i = 0) (ht : ∀ i j k, c i k ≤ c i j + c j k)
    (hgap : ∀ l, IsTour r l →
      (4 / 3 : ℝ) * objective c x < pathCost c r l r) :
    ∀ i j, i ≠ j → 0 < c i j := by
  intro i j hij
  have hnonneg : 0 ≤ c i j := by
    have h := ht i j i
    rw [hd, hs j i] at h
    linarith
  by_contra hnpos
  have hzero : c i j = 0 := le_antisymm (le_of_not_gt hnpos) hnonneg
  obtain ⟨v, a, hvr, hva, hva0⟩ : ∃ v a, v ≠ r ∧ v ≠ a ∧ c v a = 0 := by
    by_cases hir : i = r
    · exact ⟨j, i, hir ▸ hij.symm, hij.symm, by rw [hs, hzero]⟩
    exact ⟨i, j, hir, hij, hzero⟩
  let W := {u : V // u ≠ v}
  let e : Option W ≃ V := Equiv.optionSubtypeNe v
  have hcard : Fintype.card W + 1 = Fintype.card V := by
    rw [← Fintype.card_option, Fintype.card_congr e]
  have htwo : 2 ≤ Fintype.card W := by omega
  obtain ⟨z, hz, _, _, hcost⟩ :=
    fractional_metric_deletion htwo (HalfCuts.subtourFeasible_relabel e hx)
  have hprice := hcost (fun u w ↦ c (e u) (e w))
    (fun _ _ ↦ hs _ _) (fun _ _ _ ↦ ht _ _ _)
  rw [HalfCuts.objective_relabel] at hprice
  simp only [e, Equiv.optionSubtypeNe_some] at hprice
  obtain ⟨l, hl, hbound⟩ := hsmall W htwo (by omega) ⟨r, hvr.symm⟩ z hz
    (fun u w ↦ c u.val w.val) (fun _ _ ↦ hs _ _) (fun _ ↦ hd _)
      (fun _ _ _ ↦ ht _ _ _)
  obtain ⟨l', hl', heq⟩ := insert_duplicate_tour c hs ht hvr hva hva0 l hl
  have hle : pathCost c r l' r ≤ (4 / 3 : ℝ) * objective c x := by
    rw [heq]
    exact hbound.trans (mul_le_mul_of_nonneg_left hprice (by norm_num))
  exact (not_lt_of_ge hle) (hgap l' hl')

#print axioms positive_of_smaller_four_thirds

end
end FractionalCuts
