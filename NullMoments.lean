import SubtourSquares
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

namespace Localizing
open Finset

variable {E : Type*} [DecidableEq E] {M : Finset E → ℝ} {d : ℕ}

/-- A zero diagonal entry of a positive semidefinite moment matrix gives a zero row. -/
theorem PSD.zero_union (h : PSD d M) {A B : Finset E}
    (ha : A.card ≤ d) (hb : B.card ≤ d) (hz : M A = 0) :
    M (A ∪ B) = 0 := by
  by_contra hn
  let t := -(M B + 1) / (2 * M (A ∪ B))
  have ht : 2 * M (A ∪ B) * t = -(M B + 1) :=
    mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hn)
  have H := h Bool (fun b => if b then A else B) (fun b => if b then t else 1)
    (by intro b; cases b <;> assumption)
  simp only [Fintype.sum_bool,↓reduceIte,Bool.false_eq_true,union_idempotent,hz,
    union_comm B A] at H
  linarith only [ht,H]

/-- A zero moment of degree at most `d` forces zero on its multiples through degree `2*d`. -/
theorem PSD.zero_superset (h : PSD d M) {A S : Finset E}
    (ha : A.card ≤ d) (hz : M A = 0) (has : A ⊆ S) (hs : S.card ≤ 2*d) :
    M S = 0 := by
  obtain ⟨T,hat,hts,ht⟩ := exists_subsuperset_card_eq has
    (le_min ha (card_le_card has)) (min_le_right d S.card)
  have ht' : T.card ≤ d := ht.trans_le (min_le_left _ _)
  have hzt : M T = 0 := by
    simpa only [union_eq_right.mpr hat] using h.zero_union ha ht' hz
  have hb : (S \ T).card ≤ d := by rw [card_sdiff hts,ht]; omega
  simpa only [union_sdiff_of_subset hts] using h.zero_union ht' hb hzt

/-- An edge of weight zero has zero moment with each multiplier through degree `2*d`. -/
theorem PSD.forbidden (h : PSD (d+1) M) {e : E} (hz : M {e} = 0)
    (S : Finset E) (hs : S.card ≤ 2*d) : M (insert e S) = 0 := by
  exact h.zero_superset (by simp) hz (by simp) ((card_insert_le e S).trans (by omega))

/-- A mandatory edge acts as one on each multiplier through degree `2*d`. -/
theorem PSD.mandatory (h : PSD (d+1) M) {e : E} (ho : M {e} = M ∅)
    (S : Finset E) (hs : S.card ≤ 2*d) : M (insert e S) = M S := by
  have hz : M ∅ - M (insert e ∅) = 0 := by simp [ho]
  exact (sub_eq_zero.mp ((psd_sub_insert h e).zero_superset
    (by simp) hz (empty_subset S) hs)).symm

#print axioms PSD.zero_superset
#print axioms PSD.forbidden
#print axioms PSD.mandatory
end Localizing
