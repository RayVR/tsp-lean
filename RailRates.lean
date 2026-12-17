import RoundRates

/-!
The two short end segments cost a quadratic term in the number of signed rounds.
Two applications of the square-root estimate give the same threshold for the two graph families.
-/

namespace RailRates

/-- The two orders depend on the height. -/
theorem levels (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ H : ℕ, N ≤ H →
      ∃ d k : ℕ, 44*d+19 ≤ H ∧ 1 ≤ k ∧ 4*(97*k+22)^2+5*(97*k+22) ≤ d ∧
        δ*(3*((H:ℝ)+1)) ≤ (d:ℝ)^2 ∧ δ*(3*((H:ℝ)+1)) ≤ (k:ℝ)^4 ∧
        2 + 2*(12*(22*(d:ℝ)+9)*(44*d+17)) < ε*H ∧
        2 + 2*(2*(44*(d:ℝ)+54)*(22*d+27)) < ε*H := by
  obtain ⟨ρ,hρ,J,hJ⟩ := RoundRates.exists_levels ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt ((J:ℝ)^2 / ρ)
  let δ := min ρ (ρ^2*ρ) / 6
  refine ⟨δ,by unfold δ; positivity,max N J,?_⟩
  intro H hH
  obtain ⟨t,d,ht,hd,hdt,_,hd₂,herr⟩ := hJ H (by omega)
  have hJd : J ≤ d := by
    have hN' : (J:ℝ)^2 / ρ < H := hN.trans_le (by exact_mod_cast (show N ≤ H by omega))
    have h : (J:ℝ)^2 < (d:ℝ)^2 := by
      nlinarith only [(div_lt_iff₀ hρ).mp hN',hd₂]
    have hn : J^2 < d^2 := by exact_mod_cast h
    nlinarith
  obtain ⟨q,k,hq,hk,hkq,_,hk₂,_⟩ := hJ d hJd
  have hkd : 4*(97*k+22)^2+5*(97*k+22) ≤ d := by omega
  have hH₁ : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
  have hH₆ : 3*((H:ℝ)+1) ≤ 6*H := by linarith
  have hδ : 0 < δ := by unfold δ; positivity
  have hδH := mul_le_mul_of_nonneg_left hH₆ hδ.le
  have hδ₁ : δ*6 ≤ ρ := by unfold δ; rw [div_mul_cancel₀ _ (by norm_num)]; exact min_le_left _ _
  have hδ₂ : δ*6 ≤ ρ^2*ρ := by unfold δ; rw [div_mul_cancel₀ _ (by norm_num)]; exact min_le_right _ _
  have hδd : δ*(3*((H:ℝ)+1)) ≤ (d:ℝ)^2 := by
    apply hδH.trans
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hδ₁ (by positivity)).trans hd₂
  have hδk : δ*(3*((H:ℝ)+1)) ≤ (k:ℝ)^4 := by
    apply hδH.trans
    rw [← mul_assoc]
    apply (mul_le_mul_of_nonneg_right hδ₂ (by positivity)).trans
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left hd₂ (sq_nonneg ρ)).trans
    rw [← mul_pow,show 4 = 2*2 by decide,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hk₂ _
  have htd : d ≤ t := by omega
  have hdt' : 4*(97*(d:ℝ)+22)^2+5*(97*d+22) ≤ t := by exact_mod_cast hdt
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨d,k,by omega,hk,hkd,hδd,hδk,?_,?_⟩ <;>
    nlinarith only [hd',hdt',herr,hε,sq_nonneg (d:ℝ)]

#print axioms levels

end RailRates
