import TurnBalance

/-!
# Supermodular defect

Each triple has a weight that is zero or more.
A triple adds its weight to a set when all three vertices are in that set.
This sum obeys the supermodular inequality, and the size terms are equal on the two sides.
-/

namespace FractionalCuts
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {x : V → V → ℝ} {T : V → V → V → ℝ}

/-- The `defect` of a `Paired` weight obeys the supermodular inequality. -/
theorem defect_supermodular (h : Paired x T) (A B : Finset V) :
    defect T A + defect T B ≤ defect T (A ∩ B) + defect T (A ∪ B) := by
  have hm (S : Finset V) : tripleMass T S =
      ∑ v, ∑ a, ∑ b, if v ∈ S ∧ a ∈ S ∧ b ∈ S then T v a b else 0 := by
    simp only [tripleMass, ite_and, sum_ite_irrel, sum_const_zero, sum_ite_mem, univ_inter]
  have ht : tripleMass T A + tripleMass T B ≤
      tripleMass T (A ∩ B) + tripleMass T (A ∪ B) := by
    rw [hm, hm, hm, hm, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun a _ => ?_
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun b _ => ?_
    by_cases hA : v ∈ A ∧ a ∈ A ∧ b ∈ A <;> by_cases hB : v ∈ B ∧ a ∈ B ∧ b ∈ B
    · have hi : v ∈ A ∩ B ∧ a ∈ A ∩ B ∧ b ∈ A ∩ B :=
        ⟨mem_inter.mpr ⟨hA.1, hB.1⟩, mem_inter.mpr ⟨hA.2.1, hB.2.1⟩, mem_inter.mpr ⟨hA.2.2, hB.2.2⟩⟩
      have hu : v ∈ A ∪ B ∧ a ∈ A ∪ B ∧ b ∈ A ∪ B :=
        ⟨mem_union.mpr (Or.inl hA.1), mem_union.mpr (Or.inl hA.2.1), mem_union.mpr (Or.inl hA.2.2)⟩
      simp only [if_pos hA, if_pos hB, if_pos hi, if_pos hu, le_refl]
    · have hi : ¬(v ∈ A ∩ B ∧ a ∈ A ∩ B ∧ b ∈ A ∩ B) := fun hI =>
        hB ⟨(mem_inter.mp hI.1).2, (mem_inter.mp hI.2.1).2, (mem_inter.mp hI.2.2).2⟩
      have hu : v ∈ A ∪ B ∧ a ∈ A ∪ B ∧ b ∈ A ∪ B :=
        ⟨mem_union.mpr (Or.inl hA.1), mem_union.mpr (Or.inl hA.2.1), mem_union.mpr (Or.inl hA.2.2)⟩
      simp only [if_pos hA, if_neg hB, if_neg hi, if_pos hu, add_zero, zero_add, le_refl]
    · have hi : ¬(v ∈ A ∩ B ∧ a ∈ A ∩ B ∧ b ∈ A ∩ B) := fun hI =>
        hA ⟨(mem_inter.mp hI.1).1, (mem_inter.mp hI.2.1).1, (mem_inter.mp hI.2.2).1⟩
      have hu : v ∈ A ∪ B ∧ a ∈ A ∪ B ∧ b ∈ A ∪ B :=
        ⟨mem_union.mpr (Or.inr hB.1), mem_union.mpr (Or.inr hB.2.1), mem_union.mpr (Or.inr hB.2.2)⟩
      simp only [if_neg hA, if_pos hB, if_neg hi, if_pos hu, add_zero, zero_add, le_refl]
    · simp only [if_neg hA, if_neg hB, add_zero]
      split_ifs <;> linarith [h.1.nonneg v a b]
  have hc : ((A ∪ B).card : ℝ) + ((A ∩ B).card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by
    exact_mod_cast card_union_add_card_inter A B
  unfold defect
  linarith

#print axioms defect_supermodular
end
end FractionalCuts
