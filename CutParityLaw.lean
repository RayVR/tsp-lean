import Mathlib

/-!
# Four-port cut patterns

The four states encode the even patterns from a four-edge boundary.
Each state includes its complementary pattern with the same probability.
-/

namespace CutParityLaw

open Finset

noncomputable section

/-- The representative patterns are `{0,3}`, `{0,2}`, `{0,1}`, and the empty set. -/
def baseBit (s b : Fin 4) : Bool :=
  if s = 0 then decide (b = 0 ∨ b = 3)
  else if s = 1 then decide (b = 0 ∨ b = 2)
  else if s = 2 then decide (b = 0 ∨ b = 1)
  else false

/-- The Boolean parameter selects a representative pattern or its complement. -/
def stateBit (s : Fin 4) (complement : Bool) (b : Fin 4) : Bool :=
  baseBit s b ^^ complement

/-- Total probability assigned to one state and its complement. -/
def stateMass (w : Fin 4 → Bool → ℝ) (s : Fin 4) : ℝ :=
  ∑ complement, w s complement

/-- Probability of a boundary bit of value one. -/
def bitMass (w : Fin 4 → Bool → ℝ) (b : Fin 4) : ℝ :=
  ∑ s, ∑ complement, if stateBit s complement b then w s complement else 0

/-- Probability that two boundary bits differ. -/
def xorMass (w : Fin 4 → Bool → ℝ) (a b : Fin 4) : ℝ :=
  ∑ s, ∑ complement,
    if stateBit s complement a ≠ stateBit s complement b then w s complement else 0

/-- The weights give a probability distribution. -/
def Distribution (w : Fin 4 → Bool → ℝ) : Prop :=
  (∀ s complement, 0 ≤ w s complement) ∧ ∑ s, stateMass w s = 1

/-- Complementary patterns have equal probability. -/
def Complementary (w : Fin 4 → Bool → ℝ) : Prop :=
  ∀ s, w s false = w s true

/-- The feasible region in Definition 10 of Jin, Klein, and Williamson. -/
def FeasibleRegion (w : Fin 4 → Bool → ℝ) : Prop :=
  Distribution w ∧ stateMass w 0 + stateMass w 1 = 2 / 3 ∧
    1 / 3 ≤ stateMass w 1 + stateMass w 3

private theorem bitMass_eq_half (w : Fin 4 → Bool → ℝ)
    (hc : Complementary w) (hsum : ∑ s, stateMass w s = 1) (b : Fin 4) :
    bitMass w b = 1 / 2 := by
  have hc' (s : Fin 4) : w s true = w s false := (hc s).symm
  have htotal' : w 0 false + w 0 false + (w 1 false + w 1 false) +
      (w 2 false + w 2 false) + (w 3 false + w 3 false) = 1 := by
    simpa [stateMass,Fin.sum_univ_four,Fintype.sum_bool,hc'] using hsum
  have htotal :
      2 * (w 0 false + w 1 false + w 2 false + w 3 false) = 1 := by
    linarith
  fin_cases b <;>
    simp [bitMass,stateBit,baseBit,Fin.sum_univ_four,Fintype.sum_bool,hc'] <;>
    linarith

theorem xorMass_zero_one (w : Fin 4 → Bool → ℝ) :
    xorMass w 0 1 = stateMass w 0 + stateMass w 1 := by
  simp [xorMass,stateMass,stateBit,baseBit,Fin.sum_univ_four,
    Fintype.sum_bool]

theorem xorMass_zero_two (w : Fin 4 → Bool → ℝ) :
    xorMass w 0 2 = stateMass w 0 + stateMass w 2 := by
  simp [xorMass,stateMass,stateBit,baseBit,Fin.sum_univ_four,
    Fintype.sum_bool]

/-- Complementary weights in the feasible region satisfy the three boundary moment laws. -/
theorem feasibleRegion_iff_moments_of_complementary {w : Fin 4 → Bool → ℝ}
    (hc : Complementary w) :
    FeasibleRegion w ↔
      Distribution w ∧ (∀ b, bitMass w b = 1 / 2) ∧
        xorMass w 0 1 = 2 / 3 ∧ xorMass w 0 2 ≤ 2 / 3 := by
  constructor
  · rintro ⟨hd,h01,h13⟩
    refine ⟨hd,bitMass_eq_half w hc hd.2,?_,?_⟩
    · rwa [xorMass_zero_one]
    · rw [xorMass_zero_two]
      have hsum := hd.2
      have htotal : stateMass w 0 + stateMass w 1 + stateMass w 2 + stateMass w 3 = 1 := by
        simpa [Fin.sum_univ_four] using hsum
      linarith
  · rintro ⟨hd,_,h01,h02⟩
    refine ⟨hd,?_,?_⟩
    · rwa [xorMass_zero_one] at h01
    · rw [xorMass_zero_two] at h02
      have hsum := hd.2
      have htotal : stateMass w 0 + stateMass w 1 + stateMass w 2 + stateMass w 3 = 1 := by
        simpa [Fin.sum_univ_four] using hsum
      linarith

/-- Four balanced bit marginals force equal weights on complementary patterns. -/
theorem complementary_of_bitMass {w : Fin 4 → Bool → ℝ}
    (hd : Distribution w) (hm : ∀ b, bitMass w b = 1 / 2) :
    Complementary w := by
  have hsum := hd.2
  have h0 := hm 0
  have h1 := hm 1
  have h2 := hm 2
  have h3 := hm 3
  simp [stateMass,Fin.sum_univ_four,Fintype.sum_bool] at hsum
  simp [bitMass,stateBit,baseBit,Fin.sum_univ_four,Fintype.sum_bool] at h0 h1 h2 h3
  have hw0 : w 0 false = w 0 true := by linarith
  have hw1 : w 1 false = w 1 true := by linarith
  have hw2 : w 2 false = w 2 true := by linarith
  have hw3 : w 3 false = w 3 true := by linarith
  intro s
  fin_cases s
  · exact hw0
  · exact hw1
  · exact hw2
  · exact hw3

/-- Definition 10 and the three boundary moment laws are equivalent. -/
theorem feasibleRegion_iff_moments {w : Fin 4 → Bool → ℝ} :
    Complementary w ∧ FeasibleRegion w ↔
      Distribution w ∧ (∀ b, bitMass w b = 1 / 2) ∧
        xorMass w 0 1 = 2 / 3 ∧ xorMass w 0 2 ≤ 2 / 3 := by
  constructor
  · rintro ⟨hc,hr⟩
    exact (feasibleRegion_iff_moments_of_complementary hc).mp hr
  · intro h
    have hc := complementary_of_bitMass h.1 h.2.1
    exact ⟨hc,(feasibleRegion_iff_moments_of_complementary hc).mpr h⟩

/-- The first split differs with probability two-thirds. -/
theorem first_split (w : Fin 4 → Bool → ℝ) (h : FeasibleRegion w) :
    xorMass w 0 1 = 2 / 3 := by
  rw [xorMass_zero_one]
  exact h.2.1

#print axioms feasibleRegion_iff_moments
#print axioms complementary_of_bitMass
#print axioms first_split

end

end CutParityLaw
