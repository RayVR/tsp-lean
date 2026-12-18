import TripleStrength
import SubtourGroups

/-!
# The additional cut weight of large groups
-/

namespace FractionalCuts.TripleWeights
open Finset CutObjectives HalfCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Large disjoint groups gain one third of a cut unit. -/
theorem large_group_cost {U : V → V → V → ℝ} (hu : TripleWeights U)
    {J : Type} [Fintype J] [DecidableEq J] (hJ : 2 ≤ Fintype.card J)
    (A : J → Finset V) (hne : ∀ j, (A j).Nonempty)
    (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (f : V → V → ℝ) (hf : ∀ a b, 0 ≤ f a b)
    (hcross : ∀ i j, i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, 1 ≤ f a b) :
    3 * (Fintype.card J : ℝ) +
        ((univ.filter fun j ↦ 2 ≤ (A j).card ∧ 2 ≤ (A j)ᶜ.card).card : ℝ) +
        3 * ∑ j, ((A j).card : ℝ) ≤
      3 * Fintype.card V + 3 * objective f (used U) := by
  classical
  letI : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.mp hJ
  let G := univ.filter fun j ↦ 2 ≤ (A j).card ∧ 2 ≤ (A j)ᶜ.card
  have hproper (j : J) : A j ≠ univ := by
    obtain ⟨i, hij⟩ := exists_ne j
    obtain ⟨v, hv⟩ := hne i
    exact fun h ↦ disjoint_left.mp (hd i j hij) hv (h.symm ▸ mem_univ v)
  have hcut (j : J) : 2 + (if j ∈ G then (2 / 3 : ℝ) else 0) ≤
      cutWeight (used U) (A j) := by
    by_cases hj : j ∈ G
    · have hlarge : large (A j) := by simpa [G] using hj
      have hs := hu.cut_slack (A j) hlarge
      unfold slack at hs
      rw [if_pos hj]
      linarith
    · rw [if_neg hj, add_zero]
      exact hu.feasible.subtour (A j) (hne j) (hproper j)
  have hcuts : 2 * (Fintype.card J : ℝ) + (2 / 3 : ℝ) * G.card ≤
      ∑ j, cutWeight (used U) (A j) := by
    calc
      _ = ∑ j, (2 + if j ∈ G then (2 / 3 : ℝ) else 0) := by
        simp [sum_add_distrib]
        ring
      _ ≤ _ := sum_le_sum fun j _ ↦ hcut j
  have hupp := HalfCuts.subtour_group_upper hu.feasible A hd f hf hcross
  change 3 * (Fintype.card J : ℝ) + (G.card : ℝ) +
      3 * ∑ j, ((A j).card : ℝ) ≤
    3 * Fintype.card V + 3 * objective f (used U)
  linarith

#print axioms large_group_cost
end
end FractionalCuts.TripleWeights
