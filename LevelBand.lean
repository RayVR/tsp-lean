import TreeMetric
import Mathlib.Order.Interval.Finset.Nat

/-!
# Counts at a level of a tree

Each vertex can meet at most two times its radius in integer levels.
At each level, the other vertices belong to disjoint groups.
-/

namespace HalfCuts
open Finset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

/-- These vertices have a radius that covers the gap between levels t and t + 1. -/
def levelBand (h b : V → ℕ) (t : ℕ) : Finset V :=
  univ.filter fun i => h i ≤ t + b i ∧ t < h i + b i

omit [DecidableEq V] in
theorem total_band (h b : V → ℕ) (n : ℕ) :
    ∑ t ∈ range n, (levelBand h b t).card ≤ 2 * ∑ i, b i := by
  simp only [levelBand,card_filter]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← card_filter]
  refine le_trans (card_le_card (t := Ico (h i - b i) (h i + b i)) ?_) ?_
  · intro t ht
    have h₁ := (mem_filter.mp ht).2
    rw [mem_Ico]
    omega
  rw [Nat.card_Ico]
  omega

theorem cover_count {J : Type} [Fintype J] (A : J → Finset V)
    (B : Finset V) (h : ∀ i, i ∈ B ∨ ∃ j, i ∈ A j) :
    Fintype.card V ≤ B.card + ∑ j, (A j).card := by
  classical
  have hsub : univ ⊆ B ∪ univ.biUnion A := by
    intro i _
    rw [mem_union,mem_biUnion]
    simpa using h i
  rw [← card_univ]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))

end
end HalfCuts
