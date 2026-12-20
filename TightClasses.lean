import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Data.Real.Basic

/-!
# Integer sums on classes of a set family

A finite set family `T` contains the empty set, the full set, intersections,
and unions.
Each set in `T` has an integer sum for `x`.
Then each class of elements with the same sets in `T` also has an integer sum.
-/

namespace RailBridge

open Finset

/-- A map `f` sends each element to its sets in `T`.
Each fiber of `f` has an integer sum for `x`, and each set in `T` is a union
of fibers. -/
theorem tight_classes {E : Type} [Fintype E] [DecidableEq E] (x : E → ℝ)
    (T : Finset (Finset E)) (he : ∅ ∈ T) (ha : univ ∈ T)
    (hi : ∀ S ∈ T, ∀ P ∈ T, S ∩ P ∈ T)
    (hu : ∀ S ∈ T, ∀ P ∈ T, S ∪ P ∈ T)
    (hz : ∀ S ∈ T, ∃ z : ℤ, ∑ i ∈ S, x i = (z : ℝ)) :
    ∃ f : E → Finset (Finset E),
      (∀ a, ∃ z : ℤ, (∑ i ∈ univ.filter (fun i => f i = a), x i) = (z : ℝ)) ∧
      (∀ S ∈ T, ∀ i ∈ S, ∀ j, f j = f i → j ∈ S) := by
  let f : E → Finset (Finset E) := fun i => T.filter (fun S => i ∈ S)
  refine ⟨f, ?_, ?_⟩
  · intro a
    by_cases hne : (univ.filter (fun i => f i = a)).Nonempty
    · obtain ⟨i, hiC⟩ := hne
      have hfi : f i = a := (mem_filter.mp hiC).2
      let A : Finset E := (T.filter (fun S => i ∈ S)).inf id
      let B : Finset E := (T.filter (fun S => i ∉ S)).biUnion id
      have hA : A ∈ T :=
        Finset.inf_induction ha hi fun S hS => (mem_filter.mp hS).1
      have hB : B ∈ T := by
        dsimp only [B]
        rw [← Finset.sup_eq_biUnion]
        exact Finset.sup_induction he hu fun S hS => (mem_filter.mp hS).1
      have hmemA : ∀ j : E, j ∈ A ↔ ∀ S ∈ T, i ∈ S → j ∈ S := by
        intro j
        rw [← singleton_subset_iff]
        change {j} ≤ A ↔ _
        simp [A, Finset.le_inf_iff]
      have hmemB : ∀ j : E, j ∈ B ↔ ∃ S ∈ T, i ∉ S ∧ j ∈ S := by
        intro j
        simp [B, and_assoc]
      have hC : univ.filter (fun j => f j = a) = A \ B := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_sdiff, hmemA, hmemB, not_exists, not_and]
        rw [← hfi, Finset.ext_iff]
        simp only [f, mem_filter]
        constructor
        · intro h
          refine ⟨fun S hS hiS => ((h S).mpr ⟨hS, hiS⟩).2,
            fun S hS hniS hjS => hniS ((h S).mp ⟨hS, hjS⟩).2⟩
        · rintro ⟨h1, h2⟩ S
          constructor
          · rintro ⟨hS, hjS⟩
            refine ⟨hS, ?_⟩
            by_cases hiS : i ∈ S
            · exact hiS
            · exact False.elim (h2 S hS hiS hjS)
          · rintro ⟨hS, hiS⟩
            exact ⟨hS, h1 S hS hiS⟩
      have hAB : A \ B = A \ (A ∩ B) := by
        ext j
        simp
      obtain ⟨z₁, hz₁⟩ := hz A hA
      obtain ⟨z₂, hz₂⟩ := hz (A ∩ B) (hi A hA B hB)
      refine ⟨z₁ - z₂, ?_⟩
      have hsum := Finset.sum_sdiff (f := x) (inter_subset_left (s₁ := A) (s₂ := B))
      rw [hC, hAB, eq_sub_of_add_eq hsum, hz₁, hz₂, Int.cast_sub]
    · rw [not_nonempty_iff_eq_empty.mp hne]
      exact ⟨0, by simp⟩
  · intro S hS i hiS j hji
    have hmem : S ∈ f j := by
      rw [hji]
      exact mem_filter.mpr ⟨hS, hiS⟩
    exact (mem_filter.mp hmem).2

#print axioms tight_classes

end RailBridge
