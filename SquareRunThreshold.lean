import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A gap in the single passage values of chains of squares

For a path pair of lengths A ≤ B, the capacity in units of one third is
the smaller of 2 − AT and 1 + B/A − BT. At a tight interval above 2/5
with A ≥ 3, only A = 3 and A = 4 can occur. The total of the larger
lengths in each group determines a discrete lower bound on the slack.
-/

open Finset
namespace RailBridge.Subdivision

private theorem tight_gap {r M s t k : ℕ} {T : ℝ}
    (hM : 2 ≤ M) (hr : r ≤ M) (hk : 4*k ≤ t) (hk' : t ≤ 6*k)
    (hT : 2/5 < T)
    (he : 60 * (T - 2/5) * (r + s + t : ℝ) + 4*s + 9*t = 36*r + 60) :
    1 ≤ 60 * (T - 2/5) * (10*M + 1 : ℝ) ∧
      (60 * (T - 2/5) * (10*M + 1 : ℝ) = 1 → r = M) := by
  have h : 0 < 60 * (T - 2/5) := by linarith
  have hn : 0 < r + s + t := by
    by_contra! h0
    have hr0 : r = 0 := by omega
    have hs0 : s = 0 := by omega
    have ht0 : t = 0 := by omega
    norm_num [hr0, hs0, ht0] at he
  have hslack : 4*s + 9*t < 36*r + 60 := by
    have hp : 0 < (r + s + t : ℝ) := by exact_mod_cast hn
    have : 4*s + 9*t < 36*r + (60 : ℝ) := by linarith [mul_pos h hp]
    exact_mod_cast this
  by_cases hu : 4*s + 9*t + 1 = 36*r + 60
  · have hu' : 4*s + 9*t + 1 = 36*r + (60 : ℝ) := by exact_mod_cast hu
    have h₁ : r + s + t ≤ 10*r + 1 := by omega
    have h₂ : (r + s + t : ℝ) ≤ 10*r + 1 := by exact_mod_cast h₁
    have h₃ : (r : ℝ) ≤ M := by exact_mod_cast hr
    have h₄ := mul_le_mul_of_nonneg_left h₂ h.le
    refine ⟨by linarith [mul_le_mul_of_nonneg_left h₃ h.le], ?_⟩
    intro heq
    by_contra hne
    have h₅ : (r : ℝ) < M := by exact_mod_cast (lt_of_le_of_ne hr hne)
    linarith [mul_lt_mul_of_pos_left h₅ h]
  · have hu' : 4*s + 9*t + 2 ≤ 36*r + (60 : ℝ) := by
      exact_mod_cast (show 4*s + 9*t + 2 ≤ 36*r + 60 by omega)
    have hd : (r + s + t : ℝ) < 2 * (10*M + 1) := by
      exact_mod_cast (show r+s+t < 2*(10*M+1) by omega)
    have hlt : 1 < 60 * (T - 2/5) * (10*M + 1 : ℝ) := by
      linarith [mul_lt_mul_of_pos_left hd h]
    exact ⟨hlt.le, fun e => (hlt.ne' e).elim⟩

private theorem pair_shape {A B : ℕ} {T : ℝ} (hT : 2/5 < T)
    (ha : 3 ≤ A) (hab : A ≤ B)
    (hf : 0 ≤ min (2 - A*T) (1 + (B : ℝ)/A - B*T)) :
    (A = 3 ∨ A = 4 ∧ B ≤ 6) ∧
    60 * min (2 - A*T) (1 + (B : ℝ)/A - B*T) =
      60 + (20 - 60*T) * ↑(if A = 3 then B else 0) +
        (15 - 60*T) * ↑(if A = 4 then B else 0) := by
  have hl := (le_min_iff.mp hf).1
  have hr := (le_min_iff.mp hf).2
  have hsmall : A < 5 := by
    by_contra! h
    have h' : (5 : ℝ) ≤ A := by exact_mod_cast h
    nlinarith
  rcases (show A = 3 ∨ A = 4 by omega) with h|h <;> subst A
  · have hb : (3 : ℝ) ≤ B := by exact_mod_cast hab
    norm_num
    rw [min_eq_right (by nlinarith)]
    linarith
  · have hb : (4 : ℝ) ≤ B := by exact_mod_cast hab
    norm_num at hr ⊢
    have h6 : B ≤ 6 := by
      by_contra! h
      have h7 : (7 : ℝ) ≤ B := by exact_mod_cast (show 7 ≤ B by omega)
      nlinarith
    rw [min_eq_right (by nlinarith)]
    exact ⟨h6, by linarith⟩

/-- A tight interval of r squares with no short pair gives the sharp gap
above 2/5 for at most M squares. Equality requires all M squares. -/
theorem square_chain_gap {ι : Type} (S : Finset ι) (A B : ι → ℕ)
    {r M : ℕ} {T : ℝ} (hM : 2 ≤ M) (hr : r ≤ M) (hs : S.card = r + 1)
    (hT : 2/5 < T) (ha : ∀ i ∈ S, 3 ≤ A i) (hab : ∀ i ∈ S, A i ≤ B i)
    (hf : ∀ i ∈ S, 0 ≤ min (2 - A i*T) (1 + (B i : ℝ)/A i - B i*T))
    (he : ∑ i ∈ S, min (2 - A i*T) (1 + (B i : ℝ)/A i - B i*T) = r*T) :
    1 ≤ 60 * (T - 2/5) * (10*M + 1 : ℝ) ∧
      (60 * (T - 2/5) * (10*M + 1 : ℝ) = 1 → r = M) := by
  let b₃ (i : ι) := if A i = 3 then B i else 0
  let b₄ (i : ι) := if A i = 4 then B i else 0
  let c₄ (i : ι) : ℕ := if A i = 4 then 1 else 0
  have bounds (i) (hi : i ∈ S) : 4 * c₄ i ≤ b₄ i ∧ b₄ i ≤ 6 * c₄ i := by
    have h := (pair_shape hT (ha i hi) (hab i hi) (hf i hi)).1
    have h' := hab i hi
    dsimp [c₄, b₄]
    split <;> omega
  refine tight_gap (s := ∑ i ∈ S, b₃ i) (t := ∑ i ∈ S, b₄ i)
    (k := ∑ i ∈ S, c₄ i) hM hr ?_ ?_ hT ?_
  · rw [mul_sum]
    exact sum_le_sum fun i hi => (bounds i hi).1
  · rw [mul_sum]
    exact sum_le_sum fun i hi => (bounds i hi).2
  · have total : 60 * (∑ i ∈ S, min (2 - A i*T) (1 + (B i : ℝ)/A i - B i*T)) =
        ∑ i ∈ S, (60 + (20 - 60*T) * (b₃ i : ℝ) + (15 - 60*T) * (b₄ i : ℝ)) := by
      rw [mul_sum]
      exact sum_congr rfl fun i hi => (pair_shape hT (ha i hi) (hab i hi) (hf i hi)).2
    rw [he, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
      sum_const, nsmul_eq_mul, hs] at total
    push_cast at total ⊢
    linarith

#print axioms square_chain_gap

end RailBridge.Subdivision
