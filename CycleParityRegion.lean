import CutParityTriangle

/-!
# The cycle-cut transition triangle

The four coordinates are the state probabilities from the cycle-cut transition.
The definitions follow the even and odd chains in Figure 11 of Jin, Klein, and Williamson.
-/

namespace CycleParityRegion

open Matrix

noncomputable section

abbrev Distribution := Fin 4 → ℝ

def first : Distribution := ![1 / 3,1 / 3,1 / 3,0]
def second : Distribution := ![0,2 / 3,0,1 / 3]
def third : Distribution := ![2 / 3,0,0,1 / 3]

def blend (a b c : ℝ) : Distribution :=
  fun i => a * first i + b * second i + c * third i

/-- The parity triangle and the triangle of state masses use the same coefficients. -/
theorem masses_iff {w : Fin 4 → Bool → ℝ} (hw : CutParityLaw.Complementary w)
    (a b c : ℝ) :
    CutParityLaw.stateMass w = blend a b c ↔
      ∀ s t, w s t = a * CutParityLaw.corner 0 s t +
        b * CutParityLaw.corner 1 s t + c * CutParityLaw.corner 2 s t := by
  have hc (s : Fin 4) (t : Bool) :
      blend a b c s = 2 * (a * CutParityLaw.corner 0 s t +
        b * CutParityLaw.corner 1 s t + c * CutParityLaw.corner 2 s t) := by
    fin_cases s <;>
      simp +decide [blend,first,second,third,CutParityLaw.corner] <;> ring
  have ht (s : Fin 4) (t : Bool) : CutParityLaw.stateMass w s = 2 * w s t := by
    cases t <;> simp [CutParityLaw.stateMass,Fintype.sum_bool,hw s] <;> ring
  constructor
  · intro h s t
    exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
      ((ht s t).symm.trans ((congrFun h s).trans (hc s t)))
  intro h
  ext s
  rw [ht s false,h s false,hc s false]

def twist (p : Distribution) : Distribution := ![p 1,p 0,p 2,p 3]

/-- The even transition from Figure 11. -/
def evenStep (z w : ℝ) (p : Distribution) : Distribution :=
  ![p 0 / 2 + z * p 1,
    p 2 / 2 + w * p 3,
    p 0 / 2 + (1 - z) * p 1,
    p 2 / 2 + (1 - w) * p 3]

/-- The odd transition from Figure 11. -/
def oddStep (x y z w : ℝ) (p : Distribution) : Distribution :=
  ![x * p 0 + z * p 1,
    y * p 2 + w * p 3,
    (1 - x) * p 0 + (1 - z) * p 1,
    (1 - y) * p 2 + (1 - w) * p 3]

/-- Each point in the triangle has an even transition into the triangle.
The twisted child also stays in the triangle. -/
theorem even_closed {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a + b + c = 1) :
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧
      0 ≤ 1 - a / 2 ∧ 0 ≤ a / 2 ∧
      evenStep z 1 (blend a b c) = blend (1 - a / 2) 0 (a / 2) ∧
      twist (evenStep z 1 (blend a b c)) = blend (1 - a / 2) (a / 2) 0 := by
  by_cases hd : a + 2 * b = 0
  · have haz : a = 0 := by nlinarith
    have hbz : b = 0 := by nlinarith
    have hcz : c = 1 := by linarith
    refine ⟨0,by norm_num,by norm_num,by norm_num [haz],by norm_num [haz],?_,?_⟩
    · ext i
      fin_cases i <;> norm_num [evenStep,blend,first,second,third,haz,hbz,hcz,
        Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
        Matrix.vecHead,Matrix.vecTail]
    · ext i
      fin_cases i <;> norm_num [twist,evenStep,blend,first,second,third,haz,hbz,hcz,
        Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
        Matrix.vecHead,Matrix.vecTail]
  · let z := (a + b) / (a + 2 * b)
    have hden : 0 < a + 2 * b := by
      have : 0 ≤ a + 2 * b := by positivity
      exact lt_of_le_of_ne this (Ne.symm hd)
    have hz0 : 0 ≤ z := div_nonneg (by positivity) hden.le
    have hz1 : z ≤ 1 := by
      rw [div_le_one hden]
      linarith
    have hout0 : 0 ≤ 1 - a / 2 := by nlinarith
    have hout1 : 0 ≤ a / 2 := by positivity
    refine ⟨z,hz0,hz1,hout0,hout1,?_,?_⟩
    · ext i
      fin_cases i <;> simp [evenStep,blend,first,second,third,z,
        Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
        Matrix.vecHead,Matrix.vecTail]
      all_goals try linarith
      all_goals (field_simp [hd]; nlinarith)
    · ext i
      fin_cases i <;> simp [twist,evenStep,blend,first,second,third,z,
        Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
        Matrix.vecHead,Matrix.vecTail]
      all_goals try linarith
      all_goals (field_simp [hd]; nlinarith)

/-- The odd transition sends the full triangle to a point on one side.
The twisted child has the reflected distribution. -/
theorem odd_closed {a b c : ℝ} (hs : a + b + c = 1) :
    oddStep (2 / 3) (2 / 3) (2 / 3) (2 / 3) (blend a b c) =
        blend (2 / 3) 0 (1 / 3) ∧
      twist (oddStep (2 / 3) (2 / 3) (2 / 3) (2 / 3) (blend a b c)) =
        blend (2 / 3) (1 / 3) 0 := by
  constructor <;> ext i <;> fin_cases i <;>
    norm_num [twist,oddStep,blend,first,second,third,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
      Matrix.vecHead,Matrix.vecTail] <;> linarith

#print axioms masses_iff
#print axioms even_closed
#print axioms odd_closed

end
end CycleParityRegion
