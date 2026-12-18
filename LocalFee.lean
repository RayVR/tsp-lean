import BridgeExchange

/-!
# The cost of one local choice

Each of four edges can connect the same two components.
If one side of the partition has none of these edges, it can add the cheapest one.
-/

namespace RailBridge

open Finset

variable {I E : Type} [Fintype E] [DecidableEq E]

theorem fee_of_links {ends : E → I × I} {w : E → ℝ} {A B : Finset E}
    (hall : Connected ends univ)
    (h : ∀ g : I → Bool, (∀ e ∈ A, g (ends e).1 = g (ends e).2) →
      ∀ e ∈ B, g (ends e).1 = g (ends e).2) :
    fee ends w A ≤ fee ends w B := by
  obtain ⟨F, hf, heq⟩ := fee_attained (w := w) (X := B) hall
  rw [heq]
  apply fee_le hall
  intro g hg
  apply hf g
  intro j hj
  rcases mem_union.mp hj with hb | hF
  · exact h g (fun e he => hg e (mem_union_left _ he)) j hb
  · exact hg j (mem_union_right _ hF)

theorem local_fee (ends : E → I × I) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (hall : Connected ends univ) (B X U : Finset E) (hU : U ⊆ X)
    (h4 : 4 ≤ U.card)
    (hlink : ∀ g : I → Bool,
      (∀ e ∈ B, g (ends e).1 = g (ends e).2) →
      (∃ e ∈ X, g (ends e).1 ≠ g (ends e).2) →
      ∀ e ∈ U, g (ends e).1 ≠ g (ends e).2)
    (P : Finset E) (hp : P ⊆ X) :
    ∃ Q ∈ ({P, X \ P} : Finset (Finset E)),
      (∑ e ∈ Q, w e) + 2 * fee ends w (B ∪ Q) ≤
        2 / 3 * (∑ e ∈ X, w e) + 2 * fee ends w (B ∪ X) := by
  let base := fee ends w (B ∪ X)
  have hit (Q : Finset E) (e : E) (he : e ∈ U) (heQ : e ∈ Q) :
      fee ends w (B ∪ Q) ≤ base := by
    apply fee_of_links hall
    intro g hg j hj
    have hb := fun a (ha : a ∈ B) => hg a (mem_union_left Q ha)
    rcases mem_union.mp hj with hj | hj
    · exact hb j hj
    · by_contra hn
      exact hlink g hb ⟨j, hj, hn⟩ e he (hg e (mem_union_right _ heQ))
  have add_one (Q : Finset E) (e : E) (he : e ∈ U) :
      fee ends w (B ∪ Q) ≤ base + w e := by
    obtain ⟨F, hf, heq⟩ := fee_attained (w := w) (X := B ∪ insert e Q) hall
    have hconn : Connected ends (B ∪ Q ∪ insert e F) := by
      apply connected_mono hf
      intro j hj
      simp only [mem_union, mem_insert] at hj ⊢
      tauto
    apply (fee_le hall hconn).trans
    have hb := hit (insert e Q) e he (mem_insert_self _ _)
    rw [heq] at hb
    by_cases h : e ∈ F
    · rw [insert_eq_of_mem h]
      exact hb.trans (le_add_of_nonneg_right (hw e))
    · rw [sum_insert h, add_comm]
      exact add_le_add_right hb _
  have charge (Q : Finset E) :
      4 * (fee ends w (B ∪ Q) - base) ≤ ∑ e ∈ X \ Q, w e := by
    by_cases h : fee ends w (B ∪ Q) ≤ base
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr h))
        (sum_nonneg fun e _ => hw e)
    have hus : U ⊆ X \ Q := fun e he =>
      mem_sdiff.mpr ⟨hU he, fun he' => h (hit Q e he he')⟩
    have hsum : ∑ _ ∈ U, (fee ends w (B ∪ Q) - base) ≤ ∑ e ∈ U, w e :=
      sum_le_sum fun e he => sub_le_iff_le_add'.mpr (add_one Q e he)
    rw [sum_const, nsmul_eq_mul] at hsum
    have hc : (4 : ℝ) ≤ U.card := by exact_mod_cast h4
    have hle := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr (le_of_not_ge h))
    exact (hle.trans hsum).trans (sum_le_sum_of_subset_of_nonneg hus fun e _ _ => hw e)
  have h₁ := charge P
  have h₂ := charge (X \ P)
  rw [Finset.sdiff_sdiff_eq_self hp] at h₂
  have heq := sum_sdiff (f := w) hp
  obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < U.card)
  by_cases h : (∑ e ∈ P, w e) + 2 * fee ends w (B ∪ P) ≤
      2 / 3 * (∑ e ∈ X, w e) + 2 * base
  · exact ⟨P, by simp, h⟩
  refine ⟨X \ P, by simp, ?_⟩
  change _ ≤ _ + 2 * base
  by_cases heP : e ∈ P
  · linarith only [h, heq, h₂, hit P e he heP]
  · linarith only [h, heq, h₁, hit (X \ P) e he (mem_sdiff.mpr ⟨hU he, heP⟩)]

#print axioms local_fee

end RailBridge
