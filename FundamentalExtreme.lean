import FundamentalTable
import SupportClosure
import EndCycle

/-!
# Extremality of a connected three-matching table

A tight cut removes the remaining alternating matching direction.
-/

namespace FundamentalMatch

open Finset FractionalCuts
open scoped BigOperators

noncomputable section

variable {W : Type} [Fintype W] [DecidableEq W]

private theorem cut_eq_L {M H L : W → W} {w : W → W → ℝ}
    (S : Finset W)
    (hsupport : ∀ p q, q ≠ M p → q ≠ H p → q ≠ L p → w p q = 0)
    (hM : ∀ p, p ∈ S → M p ∈ S) (hH : ∀ p, p ∈ S → H p ∈ S) :
    cutWeight w S = ∑ p ∈ S, if L p ∉ S then w p (L p) else 0 := by
  unfold cutWeight crossWeight
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hL : L p ∈ S
  · rw [if_neg (not_not.mpr hL)]
    apply Finset.sum_eq_zero
    intro q hq
    have hqS : q ∉ S := Finset.mem_compl.mp hq
    apply hsupport
    · intro h
      exact hqS (h ▸ hM p hp)
    · intro h
      exact hqS (h ▸ hH p hp)
    · intro h
      exact hqS (h ▸ hL)
  · rw [if_pos hL]
    rw [Finset.sum_eq_single (L p)]
    · intro q hq hne
      have hqS : q ∉ S := Finset.mem_compl.mp hq
      apply hsupport
      · intro h
        exact hqS (h ▸ hM p hp)
      · intro h
        exact hqS (h ▸ hH p hp)
      · exact hne
    · simp [hL]

private theorem row_three {M H L : W → W} {w : W → W → ℝ}
    (hsupport : ∀ p q, q ≠ M p → q ≠ H p → q ≠ L p → w p q = 0)
    (hMH : ∀ p, M p ≠ H p) (hML : ∀ p, M p ≠ L p)
    (hHL : ∀ p, H p ≠ L p) (p : W) :
    ∑ q, w p q = w p (M p) + w p (H p) + w p (L p) := by
  calc
    ∑ q, w p q = ∑ q,
        ((if q = M p then w p q else 0) + (if q = H p then w p q else 0) +
          if q = L p then w p q else 0) := by
      apply Finset.sum_congr rfl
      intro q _
      by_cases hMq : q = M p
      · subst q
        simp [hMH p, hML p]
      by_cases hHq : q = H p
      · subst q
        simp [hMq, hHL p]
      by_cases hLq : q = L p
      · subst q
        simp [hMq, hHq]
      simp [hMq, hHq, hLq, hsupport p q hMq hHq hLq]
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_ite_eq' Finset.univ (M p),
        Finset.sum_ite_eq' Finset.univ (H p),
        Finset.sum_ite_eq' Finset.univ (L p)]
      simp

/-- The tight cut excludes each nontrivial convex decomposition of the table. -/
theorem convex_decomposition_eq_table
    (hn : 3 ≤ Fintype.card W) (M H L : W → W)
    (hHinv : Function.Involutive H)
    (hLinv : Function.Involutive L)
    (hMfix : ∀ p, M p ≠ p)
    (hMH : ∀ p, M p ≠ H p) (hML : ∀ p, M p ≠ L p)
    (hHL : ∀ p, H p ≠ L p)
    {a s t : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 2)
    (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1)
    {y z : W → W → ℝ} (hy : SubtourFeasible y) (hz : SubtourFeasible z)
    (hmix : ∀ p q, s * y p q + t * z p q = table M H L a p q)
    (hconnected : ∀ f : W → Bool,
      (∀ p, f (H p) = f p) → (∀ p, f (L p) = f p) → ∀ p q, f p = f q)
    (S : Finset W) (hSne : S.Nonempty) (hSproper : S ≠ Finset.univ)
    (hMside : ∀ p, p ∈ S → M p ∈ S) (hHside : ∀ p, p ∈ S → H p ∈ S)
    (hStight : cutWeight (table M H L a) S = 2) :
    y = table M H L a ∧ z = table M H L a := by
  classical
  have hySupport : ∀ p q, q ≠ M p → q ≠ H p → q ≠ L p → y p q = 0 := by
    intro p q hMq hHq hLq
    have hm := hmix p q
    rw [table_other a hMq hHq hLq] at hm
    have hyn := hy.nonneg p q
    have hzn := hz.nonneg p q
    nlinarith
  have hzSupport : ∀ p q, q ≠ M p → q ≠ H p → q ≠ L p → z p q = 0 := by
    intro p q hMq hHq hLq
    have hm := hmix p q
    rw [table_other a hMq hHq hLq] at hm
    have hyn := hy.nonneg p q
    have hzn := hz.nonneg p q
    nlinarith
  have hyM (p : W) : y p (M p) = 1 := by
    have hm := hmix p (M p)
    rw [table_M a hMH hML] at hm
    have hyone := HalfCuts.subtour_edge_le_one hn hy (hMfix p).symm
    have hzone := HalfCuts.subtour_edge_le_one hn hz (hMfix p).symm
    nlinarith [hst]
  have hzM (p : W) : z p (M p) = 1 := by
    have hm := hmix p (M p)
    rw [table_M a hMH hML] at hm
    have hyone := HalfCuts.subtour_edge_le_one hn hy (hMfix p).symm
    have hzone := HalfCuts.subtour_edge_le_one hn hz (hMfix p).symm
    nlinarith [hst]
  have hyHL (p : W) : y p (H p) + y p (L p) = 1 := by
    have hr := hy.row_sum p
    rw [row_three hySupport hMH hML hHL p, hyM p] at hr
    linarith
  let d : W → ℝ := fun p => y p (L p) - a
  have hdL (p : W) : d (L p) = d p := by
    unfold d
    rw [hLinv p, hy.symm]
  have hdH (p : W) : d (H p) = d p := by
    have hp := hyHL p
    have hHp := hyHL (H p)
    have hedge : y (H p) (H (H p)) = y p (H p) := by
      rw [hHinv p, hy.symm]
    unfold d
    linarith
  have hdconst (p q : W) : d p = d q := by
    by_contra hpq
    let f : W → Bool := fun r => decide (d r = d p)
    have hfH (r : W) : f (H r) = f r := by simp [f, hdH]
    have hfL (r : W) : f (L r) = f r := by simp [f, hdL]
    have heq := hconnected f hfH hfL p q
    have hfp : f p = true := by simp [f]
    have hfq : f q = false := by simp [f, Ne.symm hpq]
    rw [hfp, hfq] at heq
    contradiction
  let r : W := Classical.choice (Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card W))
  let C := S.filter fun p => L p ∉ S
  have htableSupport : ∀ p q, q ≠ M p → q ≠ H p → q ≠ L p →
      table M H L a p q = 0 := fun p q => table_other a
  have hcutY : cutWeight y S = ∑ p ∈ C, y p (L p) := by
    rw [cut_eq_L S hySupport hMside hHside]
    simpa [C] using (Finset.sum_filter (s := S) (p := fun p => L p ∉ S)
      (f := fun p => y p (L p))).symm
  have hcutT : cutWeight (table M H L a) S = ∑ p ∈ C, a := by
    rw [cut_eq_L S htableSupport hMside hHside]
    calc
      (∑ p ∈ S, if L p ∉ S then table M H L a p (L p) else 0) =
          ∑ p ∈ C, table M H L a p (L p) := by
            simpa [C] using (Finset.sum_filter (s := S) (p := fun p => L p ∉ S)
              (f := fun p => table M H L a p (L p))).symm
      _ = ∑ p ∈ C, a := by
        apply Finset.sum_congr rfl
        intro p _
        rw [table_L a hML hHL]
  have hCy : 2 ≤ cutWeight y S := hy.subtour S hSne hSproper
  have hCz : 2 ≤ cutWeight z S := hz.subtour S hSne hSproper
  have hmixCut : s * cutWeight y S + t * cutWeight z S = 2 := by
    rw [← hStight]
    unfold cutWeight crossWeight
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    exact hmix p q
  have hcutYeq : cutWeight y S = 2 := by nlinarith
  have hCne : C.Nonempty := by
    by_cases hC : C.Nonempty
    · exact hC
    · rw [Finset.not_nonempty_iff_eq_empty.mp hC] at hcutT
      simp at hcutT
      linarith [hStight]
  have hdzero : d r = 0 := by
    have heq : ∑ p ∈ C, y p (L p) = ∑ p ∈ C, a := by
      rw [← hcutY, ← hcutT, hcutYeq, hStight]
    have hyL (p : W) : y p (L p) = a + d r := by
      unfold d at hdconst ⊢
      linarith [hdconst p r]
    simp_rw [hyL] at heq
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at heq
    have hcard : (0 : ℝ) < C.card := by exact_mod_cast hCne.card_pos
    nlinarith
  have hyL (p : W) : y p (L p) = a := by
    unfold d at hdzero hdconst
    linarith [hdconst p r]
  have hyH (p : W) : y p (H p) = 1 - a := by linarith [hyHL p, hyL p]
  have hyEq : y = table M H L a := by
    funext p q
    by_cases hMq : q = M p
    · subst q
      rw [hyM, table_M a hMH hML]
    by_cases hHq : q = H p
    · subst q
      rw [hyH, table_H a hMH hHL]
    by_cases hLq : q = L p
    · subst q
      rw [hyL, table_L a hML hHL]
    rw [hySupport p q hMq hHq hLq, table_other a hMq hHq hLq]
  refine ⟨hyEq, ?_⟩
  funext p q
  have hm := hmix p q
  rw [hyEq] at hm
  have hprod : t * (z p q - table M H L a p q) = 0 := by
    calc
      t * (z p q - table M H L a p q) =
          (s * table M H L a p q + t * z p q) -
            (s + t) * table M H L a p q := by ring
      _ = 0 := by rw [hm, hst]; ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (ne_of_gt ht))

#print axioms convex_decomposition_eq_table

end

end FundamentalMatch
