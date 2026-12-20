import JointRankLaw

/-!
# Distributed cycle coverage

A distribution over vertex sets limits the total weight of sets disjoint from a nonempty set `A`.
Each vertex in `A` gives an upper limit from its deficit `d`.
Two different vertices in `A`, or the other condition on `B`, give the inequality.
-/

namespace RailBridge

open Finset

/-- The weight of sets disjoint from `A` is equal to or less than `B / 2 + ∑ i ∈ A, d i`. -/
theorem circle_absence {R V : Type} [Fintype R] [DecidableEq V]
    (U : R → Finset V) (p : R → ℝ) (hp : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1)
    (d : V → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hdef : ∀ i, d i = 1/3 - (∑ s, if i ∈ U s then p s else 0) / 2)
    (A : Finset V) (hne : A.Nonempty) (B : ℝ)
    (hB : (2 ≤ A.card ∧ 2/3 ≤ B) ∨
      4/3 - (∑ s, if Disjoint A (U s) then 0 else p s) ≤ B) :
    (∑ s, if Disjoint A (U s) then p s else 0) ≤ B / 2 + ∑ i ∈ A, d i := by
  have hmiss : ∀ i ∈ A,
      (∑ s, if Disjoint A (U s) then p s else 0) ≤ 1 / 3 + 2 * d i := by
    intro i hi
    have hsum :
        (∑ s, if Disjoint A (U s) then p s else 0) +
          (∑ s, if i ∈ U s then p s else 0) ≤ 1 := by
      rw [← sum_add_distrib, ← hp1]
      refine sum_le_sum fun s _ => ?_
      split_ifs with hdisj hmem
      · exact absurd hmem (disjoint_left.mp hdisj hi)
      · linarith
      · linarith
      · linarith [hp s]
    linarith [hdef i]
  rcases hB with ⟨hcard, hB⟩ | hB
  · obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (by omega : 1 < A.card)
    have hpair : d i + d j ≤ ∑ k ∈ A, d k := by
      rw [← sum_pair hij]
      exact sum_le_sum_of_subset_of_nonneg
        (insert_subset_iff.mpr ⟨hi, singleton_subset_iff.mpr hj⟩)
        fun k _ _ => hd k
    linarith [hmiss i hi, hmiss j hj]
  · obtain ⟨i, hi⟩ := hne
    have hpart :
        (∑ s, if Disjoint A (U s) then p s else 0) +
          (∑ s, if Disjoint A (U s) then 0 else p s) = 1 := by
      rw [← sum_add_distrib, ← hp1]
      refine sum_congr rfl fun s _ => ?_
      split_ifs <;> ring
    have hsingle : d i ≤ ∑ k ∈ A, d k :=
      single_le_sum (fun k _ => hd k) hi
    linarith [hmiss i hi]

#print axioms circle_absence

end RailBridge
