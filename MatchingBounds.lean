import MomentEvaluation
import MatchingPolynomial

namespace MatchingFactorial
open Finset Polynomial MatchingPolynomial

variable {E : Type*} [DecidableEq E]

/-- The two high-degree terms contribute at most this amount for each unit of moment error. -/
noncomputable def errorPrice (k N : ℕ) : ℝ :=
  (k.factorial : ℝ)⁻¹ * (N : ℝ)^(k+1) +
    (k : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ * (N : ℝ)^(k+2)

theorem errorPrice_nonneg (k N : ℕ) : 0 ≤ errorPrice k N := by
  unfold errorPrice
  positivity

/-- The factorial identities convert a nonnegative polynomial moment to an edge-count bound. -/
private theorem bound_of_factorials {m : Finset E → ℝ} {F : Finset E} {k : ℕ}
    (hp : 0 ≤ polyMoment F (P k) m ∅)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hA : |polyMoment F (descPochhammer ℝ (k+1)) m ∅| ≤ (F.card : ℝ)^(k+1) * ε)
    (hB : ¬ Odd k → |polyMoment F (X * descPochhammer ℝ (k+1)) m ∅| ≤
      (F.card : ℝ)^(k+2) * ε) :
    expectedCount F m ≤ k * m ∅ + errorPrice k F.card * ε := by
  obtain ⟨a,b,hp',ho,ha,hb⟩ := P_decompose (k := k)
  let A := polyMoment F (descPochhammer ℝ (k+1)) m ∅
  let B := polyMoment F (X * descPochhammer ℝ (k+1)) m ∅
  have hidentity : polyMoment F (P k) m ∅ =
      (k : ℝ) * m ∅ - expectedCount F m + a * A + b * B := by
    rw [hp',← polyMoment_X]
    simp [polyMoment,A,B]
  have h1 : a * A ≤ (k.factorial : ℝ)⁻¹ * ((F.card : ℝ)^(k+1) * ε) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul ha hA (abs_nonneg _) (by positivity)
  have h2 : b * B ≤ (k : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ * ((F.card : ℝ)^(k+2) * ε) := by
    by_cases hk : Odd k
    · rw [ho hk,zero_mul]
      positivity
    · refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul hb (hB hk) (abs_nonneg _) (by positivity)
  unfold errorPrice
  linarith only [hp,hidentity,h1,h2]

/-- Small high-order moments give an explicit error bound for the expected number of edges. -/
theorem bound_of_small_moments {m : Finset E → ℝ} {F : Finset E} {k : ℕ}
    (hp : 0 ≤ polyMoment F (P k) m ∅)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hA : ∀ B ∈ F.powersetCard (k+1), |m B| ≤ ε)
    (hB : ¬ Odd k → ∀ e ∈ F, ∀ B ∈ F.powersetCard (k+1), |m (insert e B)| ≤ ε) :
    expectedCount F m ≤ k * m ∅ + errorPrice k F.card * ε :=
  bound_of_factorials hp hε (desc_expectation_abs_le F _ m hε hA)
    (fun he => X_mul_desc_expectation_abs_le F _ m hε (hB he))

/-- A conflict in each large edge set makes the factorial terms zero at the required degree. -/
theorem bound_of_conflicts {m : Finset E → ℝ} {F : Finset E} {k t : ℕ}
    (hp : 0 ≤ polyMoment F (P k) m ∅)
    (hm : Localizing.PSD t m) (ht : 2 ≤ t) (hd : k+1 ≤ 2*t)
    (hc : ∀ B ∈ F.powersetCard (k+1), ∃ e ∈ B, ∃ f ∈ B, e ≠ f ∧ m {e,f} = 0) :
    expectedCount F m ≤ k * m ∅ := by
  have hA := desc_expectation_zero_of_conflicts F m hm ht hd hc
  have hB (ho : ¬Odd k) :
      polyMoment F (X * descPochhammer ℝ (k+1)) m ∅ = 0 := by
    obtain ⟨j,hj⟩ := Nat.not_odd_iff_even.mp ho
    exact X_mul_desc_expectation_zero_of_conflicts F m hm ht (by omega) hc
  simpa using bound_of_factorials hp (ε := 0) le_rfl
    (by simp [hA]) (by intro ho; simp [hB ho])

#print axioms bound_of_small_moments
#print axioms bound_of_conflicts
end MatchingFactorial
