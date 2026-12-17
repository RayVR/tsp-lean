import ChainMarks
import Localizing

namespace TerminalChains

variable {V T : Type} [DecidableEq V] [Fintype T]

/-- Multiplication by a polynomial in the square-free moment algebra. -/
noncomputable def tilt (R : T → Finset (V × V)) (y : T → ℝ)
    (m : Finset (V × V) → ℝ) (S : Finset (V × V)) :=
  ∑ i, y i * m (S ∪ R i)

/-- The result of multiplication by the square of the polynomial. -/
noncomputable def weighted (R : T → Finset (V × V)) (y : T → ℝ)
    (m : Finset (V × V) → ℝ) := tilt R y (tilt R y m)

open Finset

theorem weighted_eq (R : T → Finset (V × V)) (y : T → ℝ)
    (m : Finset (V × V) → ℝ) (S : Finset (V × V)) :
    weighted R y m S = ∑ i, ∑ j, y i * y j * m (S ∪ (R i ∪ R j)) := by
  simp only [weighted,tilt,mul_sum,mul_assoc,union_assoc]


variable [Fintype V] {d K : ℕ}
  {R : T → Finset (V × V)} {y : T → ℝ} {m : Finset (V × V) → ℝ}

theorem tilt_row (hR : ∀ i, (R i).card ≤ d)
    (hm : ∀ S, S.card < K → ∀ u, ∑ v, m (insert (u,v) S) = m S)
    (S : Finset (V × V)) (hb : S.card + d < K) (u : V) :
    ∑ v, tilt R y m (insert (u,v) S) = tilt R y m S := by
  unfold tilt
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [insert_union,← mul_sum]
  rw [hm _ ((card_union_le _ _).trans_lt (by have := hR i; omega)) u]

theorem weighted_row (hR : ∀ i, (R i).card ≤ d)
    (hm : ∀ S, S.card < K → ∀ u, ∑ v, m (insert (u,v) S) = m S)
    (S : Finset (V × V)) (hb : S.card + 2*d < K) (u : V) :
    ∑ v, weighted R y m (insert (u,v) S) = weighted R y m S := by
  exact tilt_row (K := K-d) hR
    (fun U hU => tilt_row hR hm U (by omega)) S (by omega) u

omit [Fintype V] in
theorem tilt_swap (h : ∀ S u v, m (insert (u,v) S) = m (insert (v,u) S))
    (S : Finset (V × V)) (u v : V) :
    tilt R y m (insert (u,v) S) = tilt R y m (insert (v,u) S) := by
  unfold tilt
  simp only [insert_union,h _ u v]

omit [Fintype V] in
theorem weighted_nonneg (hR : ∀ i, (R i).card ≤ d)
    (hm : Localizing.PSD K m) (U : Finset (V × V)) (hU : U.card + d ≤ K) :
    0 ≤ weighted R y m U := by
  have h := hm T (fun i => U ∪ R i) y
    (fun i => (card_union_le _ _).trans (by have := hR i; omega))
  rw [weighted_eq]
  simpa only [union_union_union_comm U _ U _,union_idempotent] using h

#print axioms weighted_row
#print axioms weighted_nonneg

end TerminalChains
