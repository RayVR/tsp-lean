import MatchSwitch
import TripleWeights
import Mathlib.Data.Matrix.DoublyStochastic

/-!
# An orientation of the fractional edges

A perfect matching has weight one. The other edges have the mean
of the two directed weights. Only cuts of complete pairs are necessary.
-/

namespace FundamentalMatch

open FractionalCuts Finset
noncomputable section

variable {W : Type} [Fintype W] [DecidableEq W]
variable {M : W → W} {A : Matrix W W ℝ}

/-- The unit matching and the mean of the two orientations. -/
def pairPoint (M : W → W) (A : Matrix W W ℝ) (i j : W) : ℝ :=
  (if j = M i then 1 else 0) + (A i j + A j i) / 2

theorem pairPoint_row (M : W → W) (hA : A ∈ doublyStochastic ℝ W) (i : W) :
    ∑ j, pairPoint M A i j = 2 := by
  simp [pairPoint, sum_add_distrib, ← sum_div, sum_row_of_mem_doublyStochastic hA,
    sum_col_of_mem_doublyStochastic hA]
  norm_num

/-- Keep the vertices of complete pairs in the set. -/
def completePairs (M : W → W) (S : Finset W) : Finset W :=
  S.filter fun i => M i ∈ S

omit [Fintype W] in
theorem completePairs_closed (hM : IsMatching M) (S : Finset W) (v : W) :
    M v ∈ completePairs M S ↔ v ∈ completePairs M S := by
  simp [completePairs,hM.1 v,and_comm]

omit [Fintype W] in
theorem pairPoint_internal (M : W → W) (A : Matrix W W ℝ) (S : Finset W) :
    crossWeight (pairPoint M A) S S =
      (completePairs M S).card + crossWeight A S S := by
  have ht : (∑ i ∈ S, ∑ j ∈ S, A j i) = crossWeight A S S := sum_comm
  have hu : (∑ i ∈ S, ∑ j ∈ S, if j = M i then (1 : ℝ) else 0) =
      ((completePairs M S).card : ℝ) := by
    simp [completePairs]
  unfold crossWeight pairPoint
  simp only [sum_add_distrib, ← sum_div, hu, ht, crossWeight]
  ring

/-- A cut of complete pairs bounds the directed weight in those pairs. -/
theorem closed_pair_bound (hA : A ∈ doublyStochastic ℝ W)
    (hx : SubtourFeasible (pairPoint M A)) (S : Finset W)
    (hne : S.Nonempty) (hp : S ≠ univ) (hS : ∀ v, M v ∈ S ↔ v ∈ S) :
    crossWeight A S S ≤ (S.card : ℝ) - 2 := by
  have he : completePairs M S = S := filter_true_of_mem fun i hi => (hS i).mpr hi
  have hl := hx.subtour S hne hp
  rw [cutWeight_eq_two_mul_card_sub (pairPoint_row M hA), pairPoint_internal, he] at hl
  linarith

private theorem columns_bound (hA : A ∈ doublyStochastic ℝ W) (B S : Finset W) :
    crossWeight A B S ≤ S.card := by
  unfold crossWeight
  rw [sum_comm]
  calc
    _ ≤ ∑ j ∈ S, ∑ i, A i j :=
      sum_le_sum fun j _ => sum_le_sum_of_subset_of_nonneg (subset_univ B)
        (fun i _ _ => hA.1 i j)
    _ = _ := by simp [sum_col_of_mem_doublyStochastic hA]

/-- Only the heads in the split pairs can add mass to the internal sum. -/
theorem complete_pair_mass (hM : IsMatching M) (hA : A ∈ doublyStochastic ℝ W)
    (h : ∀ B : Finset W, B.Nonempty → B ≠ univ → (∀ v, M v ∈ B ↔ v ∈ B) →
      crossWeight A B B ≤ (B.card : ℝ) - 2)
    (S : Finset W) (hs : 2 ≤ S.card) (hp : S ≠ univ) :
    crossWeight A (completePairs M S) S ≤ (S.card : ℝ) - 2 := by
  let B := completePairs M S
  have hsub : B ⊆ S := filter_subset _ _
  rcases B.eq_empty_or_nonempty with he|hne
  · have hc : 2 ≤ (S.card : ℝ) := by exact_mod_cast hs
    change crossWeight A B S ≤ _
    simpa [he,crossWeight] using sub_nonneg.mpr hc
  have hl := h B hne (fun he => hp (eq_univ_of_forall fun i => hsub (by rw [he]; exact mem_univ i)))
    (completePairs_closed hM S)
  have add : crossWeight A B (S \ B) + crossWeight A B B = crossWeight A B S := by
    unfold crossWeight
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_sdiff hsub
  have hu := columns_bound hA B (S \ B)
  rw [card_sdiff hsub, Nat.cast_sub (card_le_card hsub)] at hu
  change crossWeight A B S ≤ _
  linarith

omit [Fintype W] in
theorem pairPoint_symm (hM : IsMatching M) (A : Matrix W W ℝ) (i j : W) :
    pairPoint M A i j = pairPoint M A j i := by
  have he : j = M i ↔ i = M j := eq_comm.trans hM.1.eq_iff
  rw [pairPoint,pairPoint,if_congr he rfl rfl, add_comm (A i j)]

theorem pairPoint_feasible_iff (hM : IsMatching M) (hA : A ∈ doublyStochastic ℝ W)
    (hd : ∀ i, A i i = 0) :
    SubtourFeasible (pairPoint M A) ↔
    ∀ S : Finset W, S.Nonempty → S ≠ univ → (∀ v, M v ∈ S ↔ v ∈ S) →
      crossWeight A S S ≤ (S.card : ℝ) - 2 := by
  refine ⟨fun hx => closed_pair_bound hA hx,?_⟩
  intro h
  have hz (i : W) : pairPoint M A i i = 0 := by simp [pairPoint,hd,Ne.symm (hM.2 i)]
  have hdeg (i : W) : degree (pairPoint M A) i = 2 := by
    rw [degree,cutWeight_eq_two_mul_card_sub (pairPoint_row M hA)]
    simp [crossWeight,hz]
  refine ⟨pairPoint_symm hM A, hz, ?_, hdeg, ?_⟩
  · intro i j
    have hp := hA.1 i j
    have hq := hA.1 j i
    unfold pairPoint
    split <;> positivity
  intro S hn hp
  by_cases hs : S.card = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp hs
    exact (hdeg i).ge
  have hc : 2 ≤ S.card := by have := card_pos.mpr hn; omega
  let B := completePairs M S
  have hsub : B ⊆ S := filter_subset _ _
  have add : crossWeight A (S \ B) S + crossWeight A B S = crossWeight A S S :=
    sum_sdiff hsub
  have hu : crossWeight A (S \ B) S ≤ ((S \ B).card : ℝ) := by
    calc
      _ ≤ ∑ i ∈ S \ B, ∑ j, A i j :=
        sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (subset_univ S)
          (fun j _ _ => hA.1 i j)
      _ = _ := by simp [sum_row_of_mem_doublyStochastic hA]
  rw [card_sdiff hsub, Nat.cast_sub (card_le_card hsub)] at hu
  rw [cutWeight_eq_two_mul_card_sub (pairPoint_row M hA),pairPoint_internal]
  change 2 ≤ 2 * (S.card : ℝ) - (B.card + crossWeight A S S)
  have hb : crossWeight A B S ≤ (S.card : ℝ) - 2 := complete_pair_mass hM hA h S hc hp
  linarith

#print axioms pairPoint_feasible_iff

end
end FundamentalMatch
