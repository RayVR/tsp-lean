import MatchingBounds
import PolynomialSquares

namespace MatchingFactorial

open Finset

/-- A nonnegative count polynomial of degree at most `2*t` has nonnegative expectation. -/
theorem polynomial_nonneg {E : Type*} [DecidableEq E] {t : ℕ}
    {m : Finset E → ℝ} (h : Localizing.PSD t m) (F : Finset E)
    {p : Polynomial ℝ} (hn : ∀ x : ℝ, 0 ≤ p.eval x) (hd : p.natDegree ≤ 2*t) :
    0 ≤ polyMoment F p m ∅ := by
  obtain ⟨a,b,ha,hb,rfl⟩ := PolynomialSquares.nonnegative_eq_sq_add_sq hn hd
  exact sum_two_squares_nonneg h F ha hb

/-- A conflict in each set of `k+1` edges gives the integral count bound. -/
theorem independent_count_le {E : Type*} [DecidableEq E] {k t : ℕ} {F : Finset E}
    {m : Finset E → ℝ} (h : Localizing.PSD t m)
    (hk : 1 ≤ k) (ht : 2 ≤ t) (hd : k+1 ≤ 2*t)
    (hc : ∀ B ∈ F.powersetCard (k+1), ∃ e ∈ B, ∃ f ∈ B, e ≠ f ∧ m {e,f} = 0) :
    (∑ e ∈ F, m {e}) ≤ (k : ℝ) * m ∅ :=
  bound_of_conflicts (polynomial_nonneg h F (MatchingPolynomial.P_nonneg hk)
    (MatchingPolynomial.P_degree hd)) h ht hd hc

#print axioms polynomial_nonneg
#print axioms independent_count_le
end MatchingFactorial
