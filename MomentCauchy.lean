import SquareCompact
import NullMoments

/-!
A positive semidefinite moment matrix controls each high moment by each selected lower moment.
-/

namespace Localizing

open Finset

variable {E : Type*} [DecidableEq E]

private theorem PSD.mono_of_subset {t : ℕ} {M : Finset E → ℝ} (h : PSD t M)
    {A S : Finset E} (hAS : A ⊆ S) (hS : S.card ≤ t) : M S ≤ M A := by
  refine Finset.strongInductionOn S ?_ A hAS hS
  intro S ih A hAS hS
  by_cases hEq : A = S
  · rw [hEq]
  have hnsub : ¬S ⊆ A := by
    intro hSA
    exact hEq (Subset.antisymm hAS hSA)
  obtain ⟨e,heS,heA⟩ := not_subset.mp hnsub
  let T := S.erase e
  have hAT : A ⊆ T := by
    intro a ha
    exact mem_erase.mpr ⟨fun hae => heA (hae ▸ ha),hAS ha⟩
  have hTss : T ⊂ S := erase_ssubset heS
  have htpos : 0 < t := lt_of_lt_of_le (card_pos.mpr ⟨e,heS⟩) hS
  have hdegree : t = (t - 1) + 1 := (Nat.sub_add_cancel htpos).symm
  have hsub : PSD (t - 1) (fun U => M U - M (insert e U)) := by
    rw [hdegree] at h
    exact psd_sub_insert h e
  have hTle : T.card ≤ t - 1 := by
    rw [card_erase_of_mem heS]
    omega
  have hstep : M S ≤ M T := by
    have hn := psd_nonneg hsub hTle
    rw [insert_erase heS] at hn
    linarith
  exact hstep.trans (ih T hTss A hAT (hTle.trans (Nat.sub_le t 1)))

private theorem PSD.sq_union_le_mul {t : ℕ} {M : Finset E → ℝ} (h : PSD t M)
    {A B : Finset E} (hA : A.card ≤ t) (hB : B.card ≤ t) :
    M (A ∪ B) ^ 2 ≤ M A * M B := by
  have hA0 := psd_nonneg h hA
  rcases hA0.eq_or_lt with hAzero|hApos
  · have hzero := h.zero_union hA hB hAzero.symm
    simp [hzero,hAzero.symm]
  · let z := M (A ∪ B)
    have hquad := h Bool (fun b => if b then B else A)
      (fun b => if b then -M A else z) (by intro b; cases b <;> assumption)
    simp only [Fintype.sum_bool,↓reduceIte,Bool.false_eq_true,union_idempotent,
      union_comm B A] at hquad
    dsimp only [z] at hquad
    nlinarith

/-- A high moment squared is at most each selected lower moment. -/
theorem PSD.abs_sq_le_of_subset {t : ℕ} {M : Finset E → ℝ} (h : PSD t M)
    (hnorm : M ∅ = 1) {A S : Finset E} (hAS : A ⊆ S)
    (hA : A.card ≤ t) (hS : S.card ≤ 2 * t) : |M S| ^ 2 ≤ M A := by
  obtain ⟨T,hAT,hTS,hTcard⟩ := exists_subsuperset_card_eq hAS
    (le_min hA (card_le_card hAS)) (min_le_right t S.card)
  let B := S \ T
  have hT : T.card ≤ t := hTcard.trans_le (min_le_left _ _)
  have hB : B.card ≤ t := by
    rw [show B.card = S.card - T.card by exact card_sdiff hTS,hTcard]
    omega
  have hTB : T ∪ B = S := union_sdiff_of_subset hTS
  have hCauchy := h.sq_union_le_mul hT hB
  have hMA0 := psd_nonneg h hA
  have hMB0 := psd_nonneg h hB
  have hMTle : M T ≤ M A := h.mono_of_subset hAT hT
  have hMBle : M B ≤ 1 := by
    have habs := h.abs_le_empty (hB.trans (by omega))
    rw [hnorm] at habs
    exact (le_abs_self _).trans habs
  have hprod : M T * M B ≤ M A := by
    calc
      M T * M B ≤ M A * M B := mul_le_mul_of_nonneg_right hMTle hMB0
      _ ≤ M A * 1 := mul_le_mul_of_nonneg_left hMBle hMA0
      _ = M A := mul_one _
  rw [hTB] at hCauchy
  simpa only [sq_abs] using hCauchy.trans hprod

#print axioms PSD.abs_sq_le_of_subset

end Localizing
