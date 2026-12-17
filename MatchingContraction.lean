import OddMatching

/-!
# Contraction of tight odd sets

This module replaces the complement of an odd vertex set `S` with one vertex `none`.
If the cut weight of `S` is two, the new matrix stays in `OddMatching.Point`.
-/

namespace OddMatching
open Finset FractionalCuts

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The weight matrix on `Option ↥S` that replaces `Sᶜ` with `none`. -/
noncomputable def shrink (x : V → V → ℝ) (S : Finset V) : Option ↥S → Option ↥S → ℝ
  | some a, some b => x a b
  | some a, none => ∑ b ∈ Sᶜ, x a b
  | none, some a => ∑ b ∈ Sᶜ, x a b
  | none, none => 0

/-- If `S` is an odd set with cut weight two, `OddMatching.shrink x S` is in `OddMatching.Point`. -/
theorem Point.shrink {x : V → V → ℝ} (hx : Point x) (S : Finset V)
    (hodd : Odd S.card) (ht : cutWeight x S = 2) :
    Point (OddMatching.shrink x S) := by
  have hsym : ∀ u v, OddMatching.shrink x S u v = OddMatching.shrink x S v u := by
    rintro (_ | a) (_ | b)
    · rfl
    · rfl
    · rfl
    · exact hx.symm a b
  have hdiag : ∀ v, OddMatching.shrink x S v v = 0 := by
    rintro (_ | a)
    · rfl
    · exact hx.diag a
  have hnonneg : ∀ u v, 0 ≤ OddMatching.shrink x S u v := by
    rintro (_ | a) (_ | b)
    · exact le_rfl
    · exact Finset.sum_nonneg fun c _ => hx.nonneg b c
    · exact Finset.sum_nonneg fun c _ => hx.nonneg a c
    · exact hx.nonneg a b
  have hrow : ∀ v, ∑ w, OddMatching.shrink x S v w = 2 := by
    rintro (_ | a)
    · rw [Fintype.sum_option]
      simp only [OddMatching.shrink, zero_add]
      rw [Finset.sum_coe_sort S (fun a => ∑ b ∈ Sᶜ, x a b)]
      exact ht
    · rw [Fintype.sum_option]
      simp only [OddMatching.shrink]
      rw [Finset.sum_coe_sort S (fun b => x a.1 b), add_comm, Finset.sum_add_sum_compl]
      exact hx.row a.1
  have hodd_none : ∀ A : Finset (Option ↥S), none ∉ A → Odd A.card →
      2 ≤ cutWeight (OddMatching.shrink x S) A := by
    intro A hnone hA
    let B : Finset ↥S := A.eraseNone
    let embSome : ↥S ↪ Option ↥S := ⟨some, Option.some_injective _⟩
    let embVal : ↥S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    have hAeq : A = B.map embSome := by
      ext o
      cases o with
      | none =>
        simp [hnone, embSome]
      | some a =>
        simp [B, embSome]
    let U : Finset V := B.map embVal
    have hcard : A.card = U.card := by
      rw [hAeq, Finset.card_map, Finset.card_map]
    have hcross : crossWeight (OddMatching.shrink x S) A A = crossWeight x U U := by
      rw [hAeq]
      dsimp only [U]
      unfold crossWeight
      simp_rw [Finset.sum_map]
      rfl
    have hcut : cutWeight (OddMatching.shrink x S) A = cutWeight x U := by
      rw [cutWeight_eq_two_mul_card_sub hrow A, cutWeight_eq_two_mul_card_sub hx.row U,
        hcard, hcross]
    rw [hcut]
    exact hx.odd U (hcard ▸ hA)
  refine ⟨hsym, hdiag, hnonneg, hrow, ?_⟩
  intro A hA
  by_cases hnone : none ∈ A
  · have hnone' : none ∉ Aᶜ := by simp [hnone]
    have hcard_opt : Fintype.card (Option ↥S) = S.card + 1 := by
      rw [Fintype.card_option, Fintype.card_coe]
    have hsum_card : A.card + Aᶜ.card = S.card + 1 := by
      rw [← hcard_opt]
      exact Finset.card_add_card_compl A
    have hA' : Odd Aᶜ.card := by
      rcases hodd with ⟨k, hk⟩
      rcases hA with ⟨m, hm⟩
      refine ⟨k - m, ?_⟩
      omega
    rw [← cutWeight_compl hsym A]
    exact hodd_none Aᶜ hnone' hA'
  · exact hodd_none A hnone hA

#print axioms Point.shrink

end OddMatching
