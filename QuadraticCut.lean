import CutTrials

/-!
# A quadratic obstruction on every nonconstant tight cut

One sure crossing and three independent trials give the cut count.
The square of its deviation from two charges every odd outcome.
-/

namespace CutLaw

open Finset

variable {I : Type} [Fintype I] {p : I → ℝ} {k : I → ℕ}

private theorem pair_sum {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a+b+c = 1) : 9*a*b*c ≤ a*b + a*c + b*c := by
  nlinarith only [congrArg (fun x : ℝ => x*(a*b+a*c+b*c)) hs,
    mul_nonneg ha (sq_nonneg (b-c)), mul_nonneg hb (sq_nonneg (a-c)),
    mul_nonneg hc (sq_nonneg (a-b))]

/-- At least seven ninths of the quadratic price falls on odd rows.
This exceeds two thirds whenever the expected price is positive. -/
theorem Trials.quadratic (h : Trials p k 3) (hp : ∑ i, p i = 1)
    (hl : ∑ i, p i * (k i : ℝ) = 2) (hk : ∀ i, 1 ≤ k i ∧ k i ≤ 4) :
    7/9 * (∑ i, p i * ((k i : ℝ) - 2)^2) ≤
      ∑ i, if Odd (k i) then p i * ((k i : ℝ) - 2)^2 else 0 := by
  have hrow (i : I) :
      3 * (p i * ((k i : ℝ) - 2)^2) =
        (if Odd (k i) then p i else 0) + 2 * (p i * 2 ^ k i) +
          4 * p i - 6 * (p i * (k i : ℝ)) ∧
      (if Odd (k i) then p i * ((k i : ℝ) - 2)^2 else 0) =
        (if Odd (k i) then p i else 0) := by
    obtain ⟨hl,hu⟩ := hk i
    interval_cases k i <;> constructor <;> norm_num [Nat.odd_iff] <;> ring
  have he := sum_congr (s₁ := univ) rfl fun i _ => (hrow i).1
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,hp,hl] at he
  simp_rw [fun i => (hrow i).2]
  obtain ⟨q,hq,_,hm,ho,hp'⟩ := h.moments
  have ht := hp' 2
  rw [hp,hl,Fin.sum_univ_three] at hm
  rw [hp,Fin.prod_univ_three] at ht ho
  have hs := pair_sum (hq 0) (hq 1) (hq 2) (by linarith only [hm])
  linarith only [hs,hm,he,ho,ht]

#print axioms Trials.quadratic
end CutLaw
