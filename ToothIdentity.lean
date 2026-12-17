import CliqueTrees

/-!
# Tooth cut identity

This file gives the cut identity for one tooth and a set of disjoint handles.
The proof uses the piece sum and `internalAcross_formula`.
-/

namespace FractionalCuts
open Finset CutObjectives

variable {V : Type} [Fintype V] [DecidableEq V]

/-- For disjoint handles, two times the sum of `internalAcross` and `delta A` is equal to the sum of four terms.
These terms are `excess`, `delta A`, the outer cut, and the sum of the piece cuts. -/
theorem tooth_identity (F : Finset (Finset V))
    (hd : ∀ H ∈ F, ∀ K ∈ F, H ≠ K → Disjoint H K)
    (A : Finset V) (a b : V) :
    2 * ((∑ H ∈ F, internalAcross H A a b) + delta A a b) =
      excess F A a b + delta A a b + delta (A ∩ (covered F)ᶜ) a b +
        ∑ H ∈ F, delta (A ∩ H) a b := by
  have hind (u : V) :
      (∑ H ∈ F, if u ∈ H then (1 : ℝ) else 0) = if u ∈ covered F then 1 else 0 := by
    by_cases hu : u ∈ covered F
    · rw [if_pos hu]
      obtain ⟨H, hH, huH⟩ := mem_biUnion.mp hu
      rw [sum_eq_single H]
      · exact if_pos huH
      · intro K hK hne
        exact if_neg fun huK => disjoint_left.mp (hd K hK H hH hne) huK huH
      · intro hnot
        exact (hnot hH).elim
    · rw [if_neg hu]
      refine sum_eq_zero fun K hK => if_neg fun huK => hu ?_
      exact mem_biUnion.mpr ⟨K, hK, huK⟩
  have hpieces :
      (∑ H ∈ F, delta (A ∩ H) a b) = excess F A a b + delta (A ∩ covered F) a b := by
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A
    · have hS (S : Finset V) : delta (A ∩ S) a b = internalAcross S A a b := by
        simp [internalAcross, delta, ha, hb]
      simp only [hS, excess]
      ring
    · have hex : excess F A a b = 0 := by
        simp [excess, internalAcross, hb]
      have hS (S : Finset V) : delta (A ∩ S) a b = if a ∈ S then 1 else 0 := by
        by_cases haS : a ∈ S <;> simp [delta, ha, hb, haS]
      simp only [hS, hex, zero_add]
      exact hind a
    · have hex : excess F A a b = 0 := by
        simp [excess, internalAcross, ha]
      have hS (S : Finset V) : delta (A ∩ S) a b = if b ∈ S then 1 else 0 := by
        by_cases hbS : b ∈ S <;> simp [delta, ha, hb, hbS]
      simp only [hS, hex, zero_add]
      exact hind b
    · simp [excess, internalAcross, delta, ha, hb]
  have hcov := internalAcross_formula (covered F) A a b
  have hex : excess F A a b =
      (∑ H ∈ F, internalAcross H A a b) - internalAcross (covered F) A a b := rfl
  linarith

#print axioms tooth_identity

end FractionalCuts
