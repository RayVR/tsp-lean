import CutParityLaw

/-!
# An obstruction on three adjacent vertices

Use the same edge of two children in their incidence pairs at the parent.
The sum of the three probabilities of different bits is at most two.
-/

namespace CutParityLaw

open Finset

noncomputable section

variable {Ω : Type} [Fintype Ω]

/-- Probability of unequal bits on a common finite space. -/
def difference (μ : Ω → ℝ) (x y : Ω → Bool) : ℝ :=
  ∑ i, if x i ≠ y i then μ i else 0

/-- At most two of the three differences occur. -/
theorem difference_sum_le (μ : Ω → ℝ) (hμ : ∀ i, 0 ≤ μ i) (hs : ∑ i, μ i = 1)
    (x y z : Ω → Bool) :
    difference μ x y + difference μ x z + difference μ y z ≤ 2 := by
  unfold difference
  rw [← sum_add_distrib,← sum_add_distrib]
  calc
    _ ≤ ∑ i, 2 * μ i := by
      apply sum_le_sum
      intro i _
      cases x i <;> cases y i <;> cases z i <;> simp <;> linarith [hμ i]
    _ = 2 := by rw [← mul_sum,hs,mul_one]

abbrev Pattern := Fin 4 × Bool

def parity (p : Pattern) (i : Fin 4) : Bool := stateBit p.1 p.2 i

/-- The probability of each of the eight even patterns. -/
def Projects (μ : Ω → ℝ) (r : Ω → Pattern) (w : Fin 4 → Bool → ℝ) : Prop :=
  ∀ s b, (∑ i, if r i = (s,b) then μ i else 0) = w s b

theorem Projects.difference_eq {μ : Ω → ℝ} {r : Ω → Pattern} {w : Fin 4 → Bool → ℝ}
    (hw : Projects μ r w) (a b : Fin 4) :
    difference μ (fun i => parity (r i) a) (fun i => parity (r i) b) = xorMass w a b := by
  let D (p : Pattern) := parity p a ≠ parity p b
  classical
  calc
    _ = ∑ i, ∑ p : Pattern, if r i = p then (if D p then μ i else 0) else 0 := by
      simp [difference,D]
    _ = ∑ p : Pattern, if D p then w p.1 p.2 else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      rintro ⟨s,c⟩ _
      by_cases h : D (s,c)
      · simpa only [h,↓reduceIte] using hw s c
      simp [h]
    _ = xorMass w a b := by rw [Fintype.sum_prod_type]; rfl

/-- Two children require odd parity on the pair of a root edge and their common edge. -/
theorem shared_edge_bound {μ : Ω → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hs : ∑ i, μ i = 1)
    {r : Ω → Pattern} {w : Fin 4 → Bool → ℝ} (hw : Projects μ r w)
    (a b : Fin 4) (z : Ω → Bool)
    (ha : 2 / 3 ≤ difference μ (fun i => parity (r i) a) z)
    (hb : 2 / 3 ≤ difference μ (fun i => parity (r i) b) z) :
    xorMass w a b ≤ 2 / 3 := by
  rw [← hw.difference_eq]
  linarith [difference_sum_le μ hμ hs
    (fun i => parity (r i) a) (fun i => parity (r i) b) z]

/-- State masses (0, 2/3, 1/3, 0) force two opposite bits to differ. -/
theorem forbidden_parent :
    ∃ w, Complementary w ∧ FeasibleRegion w ∧ xorMass w 0 3 = 1 := by
  refine ⟨fun s _ => if s = 1 then 1 / 3 else if s = 2 then 1 / 6 else 0,
    fun _ => rfl,⟨⟨?_,?_⟩,?_,?_⟩,?_⟩
  · intro s _
    fin_cases s <;> simp +decide
  all_goals simp +decide [xorMass,stateBit,baseBit,stateMass,Fintype.sum_bool,Fin.sum_univ_four] <;> norm_num

#print axioms difference_sum_le
#print axioms Projects.difference_eq
#print axioms shared_edge_bound
#print axioms forbidden_parent

end
end CutParityLaw
