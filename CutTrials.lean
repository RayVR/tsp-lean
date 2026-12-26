import CutProducts
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Cut counts with one sure crossing

The probability generating polynomial can carry the mass of an event.
No division by that mass is necessary.
-/

namespace CutLaw
open Finset

variable {I : Type} [Fintype I] {p : I → ℝ} {k : I → ℕ} {n : ℕ}

/-- One sure crossing and n independent trials. Zero parameters are permitted. -/
def Trials (p : I → ℝ) (k : I → ℕ) (n : ℕ) : Prop :=
  ∃ q : Fin n → ℝ, (∀ j, 0 ≤ q j) ∧ (∀ j, q j ≤ 1) ∧
    ∀ t : ℝ, (∑ i, p i * t ^ k i) =
      (∑ i, p i) * (t * ∏ j, (1 - q j + q j * t))

/-- Differentiate at one for the mean and evaluate at minus one for parity. -/
theorem Trials.moments (h : Trials p k n) :
    ∃ q : Fin n → ℝ, (∀ j, 0 ≤ q j) ∧ (∀ j, q j ≤ 1) ∧
      (∑ i, p i * (k i : ℝ)) = (∑ i, p i) * (1 + ∑ j, q j) ∧
      (∑ i, if Odd (k i) then p i else 0) =
        (∑ i, p i) * ((1 + ∏ j, (1 - 2 * q j)) / 2) ∧
      ∀ t : ℝ, (∑ i, p i * t ^ k i) = (∑ i, p i) * (t * ∏ j, (1 - q j + q j * t)) := by
  obtain ⟨q,hq,hb,hp⟩ := h
  refine ⟨q,hq,hb,?_,?_,hp⟩
  · have hleft : HasDerivAt (fun t : ℝ => ∑ i, p i * t ^ k i)
        (∑ i, p i * (k i : ℝ)) 1 := by
      apply HasDerivAt.sum (A := fun i (t : ℝ) => p i * t ^ k i)
      intro i _
      simpa using (hasDerivAt_pow (k i) (1 : ℝ)).const_mul (p i)
    let f (j : Fin n) (t : ℝ) := 1 - q j + q j * t
    have hf (j : Fin n) (_ : j ∈ univ) : HasDerivAt (f j) (q j) 1 := by
      simpa [f] using (((hasDerivAt_id' (1 : ℝ)).const_mul (q j)).const_add (1 - q j))
    have hx : ∀ j, f j 1 = 1 := fun j => by simp [f]
    have hprod : HasDerivAt (fun t => ∏ j, f j t) (∑ j, q j) 1 := by
      simpa only [hx,prod_const_one,one_smul] using HasDerivAt.finset_prod hf
    rw [funext hp] at hleft
    apply hleft.unique
    simpa only [hx,prod_const_one,one_mul] using
      ((hasDerivAt_id' (1 : ℝ)).mul hprod).const_mul (∑ i, p i)
  have he (i) : p i * (-1 : ℝ) ^ k i = p i - 2 * (if Odd (k i) then p i else 0) := by
    rcases Nat.even_or_odd (k i) with ho|ho
    · rw [ho.neg_one_pow,if_neg (Nat.not_odd_iff_even.mpr ho)]
      ring
    rw [ho.neg_one_pow,if_pos ho]
    ring
  have ht (j) : 1 - q j + q j * (-1) = 1 - 2 * q j := by ring
  have hm := hp (-1)
  simp_rw [he,ht,sum_sub_distrib,← mul_sum] at hm
  linarith

theorem Trials.fixed (h : Trials p k n) (hp : ∑ i, p i = 1)
    (hl : 2 ≤ ∑ i, p i * (k i : ℝ)) :
    (∑ i, if Odd (k i) then p i else 0) ≤ (∑ i, p i * (k i : ℝ)) / 3 := by
  obtain ⟨q,hq,hb,hm,ho,_⟩ := h.moments
  rw [hp,one_mul] at hm ho
  rw [hm,ho]
  exact signed_product univ hq hb (by linarith)

/-- A tight cut with at most four positive edges. -/
theorem Trials.tight (h : Trials p k 3) (hp : ∑ i, p i = 1)
    (hl : ∑ i, p i * (k i : ℝ) = 2) :
    (∑ i, if Odd (k i) then p i else 0) ≤ 14/27 := by
  obtain ⟨q,hq,_,hm,ho,_⟩ := h.moments
  rw [hp,one_mul,Fin.sum_univ_three] at hm
  rw [ho,hp,one_mul,Fin.prod_univ_three]
  have hu (j) : 1 - 2 * q j ≤ 1 := by linarith [hq j]
  linarith [tight_three (hu 0) (hu 1) (hu 2) (by linarith)]

/-- A tight cut after an observation. The weights can have total mass below one. -/
theorem Trials.observed (h : Trials p k 3) (hp : 0 < ∑ i, p i)
    (hl : 3/2 * (∑ i, p i) ≤ ∑ i, p i * (k i : ℝ))
    (hu : (∑ i, p i * (k i : ℝ)) ≤ 5/2 * (∑ i, p i)) :
    (∑ i, if Odd (k i) then p i else 0) ≤ 35/54 * (∑ i, p i) := by
  obtain ⟨q,hq,_,hm,ho,_⟩ := h.moments
  rw [Fin.sum_univ_three] at hm
  rw [hm,mul_comm (3/2)] at hl
  replace hl := le_of_mul_le_mul_left hl hp
  rw [hm,mul_comm (5/2)] at hu
  replace hu := le_of_mul_le_mul_left hu hp
  rw [ho,Fin.prod_univ_three,mul_comm (35/54)]
  apply mul_le_mul_of_nonneg_left _ hp.le
  have hb (j) : 1 - 2 * q j ≤ 1 := by linarith [hq j]
  linarith [observed_three (hb 0) (hb 1) (hb 2) (by linarith) (by linarith)]

#print axioms Trials.moments
#print axioms Trials.fixed
#print axioms Trials.tight
#print axioms Trials.observed
end CutLaw
