import CliqueTrees

/-!
The `excess` and charge terms bound the sum of internal tooth turns.
-/

namespace FractionalCuts

open Finset CutObjectives

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- `excess` is nonnegative. -/
theorem excess_nonneg (F : Finset (Finset V)) (A : Finset V) (a b : V) :
    0 ≤ excess F A a b := by
  by_cases haA : a ∈ A <;> by_cases hbA : b ∈ A
  · unfold excess internalAcross
    simp only [haA, hbA, and_self, if_pos]
    have hsum : 0 ≤ ∑ H ∈ F, delta H a b :=
      sum_nonneg fun H _ => delta_nonneg H a b
    by_cases haC : a ∈ covered F <;> by_cases hbC : b ∈ covered F
    · have hcov : delta (covered F) a b = 0 := by simp [delta, haC, hbC]
      rw [hcov, sub_zero]
      exact hsum
    · obtain ⟨H, hHF, haH⟩ := mem_biUnion.mp haC
      change a ∈ H at haH
      have hbH : b ∉ H := fun hbH => hbC (mem_biUnion.mpr ⟨H, hHF, hbH⟩)
      have hle : delta H a b ≤ ∑ H ∈ F, delta H a b :=
        single_le_sum (fun H _ => delta_nonneg H a b) hHF
      have hdelta : delta H a b = 1 := by simp [delta, haH, hbH]
      rw [hdelta] at hle
      have hcov : delta (covered F) a b = 1 := by simp [delta, haC, hbC]
      rw [hcov]
      exact sub_nonneg.mpr hle
    · obtain ⟨H, hHF, hbH⟩ := mem_biUnion.mp hbC
      change b ∈ H at hbH
      have haH : a ∉ H := fun haH => haC (mem_biUnion.mpr ⟨H, hHF, haH⟩)
      have hle : delta H a b ≤ ∑ H ∈ F, delta H a b :=
        single_le_sum (fun H _ => delta_nonneg H a b) hHF
      have hdelta : delta H a b = 1 := by simp [delta, haH, hbH]
      rw [hdelta] at hle
      have hcov : delta (covered F) a b = 1 := by simp [delta, haC, hbC]
      rw [hcov]
      exact sub_nonneg.mpr hle
    · have hcov : delta (covered F) a b = 0 := by simp [delta, haC, hbC]
      rw [hcov, sub_zero]
      exact hsum
  · simp [excess, internalAcross, hbA]
  · simp [excess, internalAcross, haA]
  · simp [excess, internalAcross, haA, hbA]

/-- `inside_le` gives a limit for all internal tooth turns. -/
theorem inside_le (F : Finset (Finset V)) (A : Finset V) (v a b : V)
    (hab : a ≠ b) :
    (∑ H ∈ F, insideTurn H A v a b) ≤
      (excess F A v a + excess F A v b) +
        charge (A ∩ (covered F)ᶜ) v a b +
          ∑ H ∈ F, charge (A ∩ H) v a b := by
  have heva := excess_nonneg F A v a
  have hevb := excess_nonneg F A v b
  have heab := excess_nonneg F A a b
  have hchargeOutside := charge_nonneg (A ∩ (covered F)ᶜ) v a b
  have hcharges : 0 ≤ ∑ H ∈ F, charge (A ∩ H) v a b :=
    sum_nonneg fun H _ => charge_nonneg _ _ _ _
  by_cases hvA : v ∈ A
  · by_cases haA : a ∈ A
    · by_cases hbA : b ∈ A
      · by_cases hvC : v ∈ covered F
        · have hinside (H : Finset V) :
              2 * insideTurn H A v a b =
                internalAcross H A v a + internalAcross H A v b -
                  internalAcross H A a b := by
            simpa [insideTurn, internalAcross, hvA, haA, hbA] using
              turn_formula H v a b
          have hsum := sum_congr rfl fun H (_ : H ∈ F) => hinside H
          simp only [← mul_sum, sum_add_distrib, sum_sub_distrib] at hsum
          have hcovered :
              2 * turn (covered F) v a b =
                internalAcross (covered F) A v a +
                  internalAcross (covered F) A v b -
                    internalAcross (covered F) A a b := by
            simpa [internalAcross, hvA, haA, hbA] using
              turn_formula (covered F) v a b
          have hexcess :
              2 * (∑ H ∈ F, insideTurn H A v a b) =
                2 * turn (covered F) v a b + excess F A v a +
                  excess F A v b - excess F A a b := by
            unfold excess
            linarith
          have hturnCharge : turn (covered F) v a b ≤
              charge (A ∩ (covered F)ᶜ) v a b := by
            by_cases ht : turn (covered F) v a b = 0
            · rw [ht]
              exact hchargeOutside
            · have hcond :
                  (v ∉ covered F ∧ a ∈ covered F ∧ b ∈ covered F) ∨
                    (v ∈ covered F ∧ a ∉ covered F ∧ b ∉ covered F) := by
                by_contra hc
                exact ht (by simp [turn, hc])
              rcases hcond with hcond | hcond
              · exact (hcond.1 hvC).elim
              · have heq : turn (A ∩ (covered F)ᶜ) v a b =
                    turn (covered F) v a b := by
                  simp [turn, hvA, haA, hbA, hvC, hcond.2.1, hcond.2.2]
                rw [← heq]
                exact turn_le_charge (A ∩ (covered F)ᶜ) v a b hab
                  (by simp [hvC])
          linarith
        · have hterm (H : Finset V) (hHF : H ∈ F) :
              insideTurn H A v a b ≤ charge (A ∩ H) v a b := by
            have hvH : v ∉ H := fun hvH => hvC (mem_biUnion.mpr ⟨H, hHF, hvH⟩)
            have heq : insideTurn H A v a b = turn (A ∩ H) v a b := by
              simp [insideTurn, turn, hvA, haA, hbA]
            rw [heq]
            exact turn_le_charge (A ∩ H) v a b hab (by simp [hvH])
          have hsum : (∑ H ∈ F, insideTurn H A v a b) ≤
              ∑ H ∈ F, charge (A ∩ H) v a b :=
            sum_le_sum fun H hHF => hterm H hHF
          linarith
      · simp [insideTurn, hbA]
        linarith
    · simp [insideTurn, haA]
      linarith
  · simp [insideTurn, hvA]
    linarith

#print axioms excess_nonneg
#print axioms inside_le

end

end FractionalCuts
