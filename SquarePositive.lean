import SquareInterpolation

/-!
The interpolation weights can be positive or negative.
The square inequality uses positive weights with a small total mass.
-/

namespace DirectedGap
open Finset

private theorem square_transfer {d : ℕ} {z K : ℝ} {w a : ℕ → ℝ}
    (hK : 0 < K) (hm : ∑ j ∈ range (d+1), |w j| ≤ K)
    (hz : z = ∑ j ∈ range (d+1), w j * a j) :
    z^2 ≤ ∑ j ∈ range (d+1), K * |w j| * a j ^ 2 := by
  have h (j : ℕ) :
      2*K*z*(w j * a j) ≤ K*(K*|w j| * a j^2) + |w j| * z^2 := by
    rcases le_total 0 (w j) with hw|hw
    · rw [abs_of_nonneg hw]
      nlinarith only [mul_nonneg hw (sq_nonneg (K*a j-z))]
    · rw [abs_of_nonpos hw]
      nlinarith only [mul_nonneg (neg_nonneg.mpr hw) (sq_nonneg (K*a j+z))]
  have hs := sum_le_sum (s := range (d+1)) (fun j _ => h j)
  rw [← mul_sum,← hz,sum_add_distrib,← mul_sum,← sum_mul] at hs
  apply le_of_mul_le_mul_left _ hK
  nlinarith only [hs,mul_le_mul_of_nonneg_right hm (sq_nonneg z)]

/-- A quadratic grid gives a square inequality with total mass near one. -/
theorem positive_interpolation (d B : ℕ) (hB : 8 ≤ B) :
    ∃ γ : ℕ → ℝ,
      (∀ j, 0 ≤ γ j) ∧
      1 + 16/(B:ℝ) ≤ γ 0 ∧
      (∑ j ∈ range (d+1), γ j) ≤ 1 + 64/(B:ℝ) ∧
      ∀ p : Polynomial ℝ, p.natDegree ≤ d →
        (p.eval 0)^2 ≤ ∑ j ∈ range (d+1), γ j * (p.eval ((1+B*j^2:ℕ):ℝ))^2 := by
  obtain ⟨w,h0,hm,hp⟩ := square_interpolation d B hB
  let K := 1+16/(B:ℝ)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨fun j => K * |w j|,fun _ => mul_nonneg hK.le (abs_nonneg _),?_,?_,?_⟩
  · exact le_mul_of_one_le_right hK.le (h0.trans (le_abs_self _))
  · rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left hm hK.le).trans ?_
    dsimp only [K]
    have hb : (8:ℝ) ≤ B := by exact_mod_cast hB
    have hb' : (0:ℝ) < B := by linarith
    have hu : (16:ℝ)/B ≤ 2 := (div_le_iff₀ hb').2 (by linarith)
    rw [show (64:ℝ)/B = 4*(16/B) by ring]
    nlinarith [show (0:ℝ) ≤ 16/B by positivity]
  · exact fun p h => square_transfer hK hm (hp p h)

#print axioms positive_interpolation

end DirectedGap
