import BridgeExchange

/-!
# The cost of four combinations of edges

Each of two cycles splits into two sets. A choice of one set from each
cycle gives a graph that can have multiple components. The exchange
inequality bounds the sum of the four minimum completion costs.
-/

namespace RailBridge

open Finset
open scoped BigOperators

noncomputable section

variable {V E : Type} [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
private theorem connected_univ {ends : E → V × V} {C : Finset E}
    (hC : Connected ends C) : Connected ends Finset.univ := by
  intro f hf i j
  exact hC f (fun e _ => hf e (Finset.mem_univ e)) i j

theorem fee_subset_average (ends : E → V × V) (w : E → ℝ)
    (S C : Finset E) (n : ℕ) (hw : ∀ e, 0 ≤ w e) (hSC : S ⊆ C)
    (hC : Connected ends C)
    (herase : ∀ e ∈ C \ S, Connected ends (C.erase e))
    (hcard : (C \ S).card ≤ n) (hn : 1 ≤ n) :
    (n : ℝ) * fee ends w S ≤
      ((n : ℝ) - 1) * ∑ e ∈ C \ S, w e := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let D := C \ S
  have hall : Connected ends Finset.univ := connected_univ hC
  have hunion : S ∪ D = C := by
    apply Finset.Subset.antisymm
    · exact Finset.union_subset hSC (Finset.sdiff_subset.trans (Subset.rfl))
    · intro e he
      by_cases heS : e ∈ S
      · exact Finset.mem_union_left _ heS
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨he, heS⟩)
  by_cases hD : D = ∅
  · have hSCeq : S = C := by
      apply Finset.Subset.antisymm hSC
      intro e he
      have : e ∈ S ∪ D := by simpa [hunion] using he
      simpa [hD] using this
    have hCS : Connected ends S := by simpa [hSCeq] using hC
    rw [fee_zero hCS hw]
    simp [hSCeq]
  · have hDne : D.Nonempty := Finset.nonempty_iff_ne_empty.mpr hD
    have hbasic : fee ends w S ≤ ∑ q ∈ D, w q := by
      apply fee_le hall
      rwa [hunion]
    have hfee0 : 0 ≤ fee ends w S := by
      obtain ⟨F, _, hfee⟩ := fee_attained (ends := ends) (w := w) (X := S) hall
      rw [hfee]
      exact Finset.sum_nonneg fun e _ => hw e
    have hcost0 : 0 ≤ ∑ q ∈ D, w q :=
      Finset.sum_nonneg fun e _ => hw e
    have hone (e : E) (he : e ∈ D) :
        fee ends w S ≤ ∑ q ∈ D.erase e, w q := by
      apply fee_le hall
      have heC : e ∈ C \ S := by simpa [D] using he
      have hset : S ∪ D.erase e = C.erase e := by
        ext q
        by_cases hqS : q ∈ S
        · have hqC := hSC hqS
          have hne : q ≠ e := by
            intro hqe
            subst q
            exact (Finset.mem_sdiff.mp heC).2 hqS
          simp [D, hqS, hqC, hne]
        · simp [D, hqS]
      rw [hset]
      exact herase e heC
    have havg : ((D.card : ℕ) : ℝ) * fee ends w S ≤
        (((D.card : ℕ) : ℝ) - 1) * ∑ q ∈ D, w q := by
      calc
        ((D.card : ℕ) : ℝ) * fee ends w S = ∑ e ∈ D, fee ends w S := by simp
        _ ≤ ∑ e ∈ D, ∑ q ∈ D.erase e, w q :=
          Finset.sum_le_sum fun e he => hone e he
        _ = ∑ e ∈ D, ((∑ q ∈ D, w q) - w e) := by
          apply Finset.sum_congr rfl
          intro e he
          rw [← D.sum_erase_add w he]
          ring
        _ = (((D.card : ℕ) : ℝ) - 1) * ∑ q ∈ D, w q := by
          simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
          ring
    have hcast : ((D.card : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard
    have hrest : ((n : ℝ) - (D.card : ℝ)) * fee ends w S ≤
        ((n : ℝ) - (D.card : ℝ)) * ∑ q ∈ D, w q :=
      mul_le_mul_of_nonneg_left hbasic (sub_nonneg.mpr hcast)
    simpa [D] using (show (n : ℝ) * fee ends w S ≤
        ((n : ℝ) - 1) * ∑ q ∈ D, w q by linarith)

theorem four_choice_fee (ends : E → V × V) (w : E → ℝ)
    (P Q R S : Finset E) (n : ℕ) (hw : ∀ e, 0 ≤ w e) (hn : 1 ≤ n)
    (hPQ : Disjoint P Q) (hRS : Disjoint R S)
    (hPQconn : Connected ends (P ∪ Q)) (hRSconn : Connected ends (R ∪ S))
    (hPQerase : ∀ e ∈ P ∪ Q, Connected ends ((P ∪ Q).erase e))
    (hRSerase : ∀ e ∈ R ∪ S, Connected ends ((R ∪ S).erase e))
    (hP : P.card ≤ n) (hQ : Q.card ≤ n) (hR : R.card ≤ n) (hS : S.card ≤ n) :
    2 * (n : ℝ) *
        (fee ends w (P ∪ R) + fee ends w (P ∪ S) +
          fee ends w (Q ∪ R) + fee ends w (Q ∪ S)) ≤
      ((n : ℝ) - 1) *
        ((∑ e ∈ P, w e) + (∑ e ∈ Q, w e) +
          (∑ e ∈ R, w e) + ∑ e ∈ S, w e) := by
  have hall : Connected ends Finset.univ := connected_univ hPQconn
  have hzeroPQ : fee ends w (P ∪ Q) = 0 := fee_zero hPQconn hw
  have hzeroRS : fee ends w (R ∪ S) = 0 := fee_zero hRSconn hw
  have hzeroPQR : fee ends w ((P ∪ R) ∪ S) = 0 :=
    fee_zero (connected_mono hRSconn (by
      intro e he
      rcases Finset.mem_union.mp he with he | he
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ he)
      · exact Finset.mem_union_right _ he)) hw
  have hzeroQRS : fee ends w ((Q ∪ R) ∪ S) = 0 :=
    fee_zero (connected_mono hRSconn (by
      intro e he
      rcases Finset.mem_union.mp he with he | he
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ he)
      · exact Finset.mem_union_right _ he)) hw
  have hzeroPRQ : fee ends w ((P ∪ R) ∪ Q) = 0 :=
    fee_zero (connected_mono hPQconn (by
      intro e he
      rcases Finset.mem_union.mp he with he | he
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ he)
      · exact Finset.mem_union_right _ he)) hw
  have hzeroPSQ : fee ends w ((P ∪ S) ∪ Q) = 0 :=
    fee_zero (connected_mono hPQconn (by
      intro e he
      rcases Finset.mem_union.mp he with he | he
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ he)
      · exact Finset.mem_union_right _ he)) hw
  have hrowP := fee_union (w := w) hall P (P ∪ R) S Finset.subset_union_left
  have hrowQ := fee_union (w := w) hall Q (Q ∪ R) S Finset.subset_union_left
  have hcolR := fee_union (w := w) hall R (P ∪ R) Q Finset.subset_union_right
  have hcolS := fee_union (w := w) hall S (P ∪ S) Q Finset.subset_union_right
  rw [hzeroPQR] at hrowP
  rw [hzeroQRS] at hrowQ
  rw [hzeroPRQ] at hcolR
  rw [hzeroPSQ] at hcolS
  rw [Finset.union_comm R Q] at hcolR
  rw [Finset.union_comm S Q] at hcolS
  have hfeeP := fee_subset_average ends w P (P ∪ Q) n hw Finset.subset_union_left
    hPQconn (fun e he => hPQerase e (Finset.mem_sdiff.mp he).1)
    (by simpa [Finset.union_sdiff_cancel_left hPQ] using hQ) hn
  have hfeeQ := fee_subset_average ends w Q (P ∪ Q) n hw Finset.subset_union_right
    hPQconn (fun e he => hPQerase e (Finset.mem_sdiff.mp he).1)
    (by simpa [Finset.union_sdiff_cancel_right hPQ] using hP) hn
  have hfeeR := fee_subset_average ends w R (R ∪ S) n hw Finset.subset_union_left
    hRSconn (fun e he => hRSerase e (Finset.mem_sdiff.mp he).1)
    (by simpa [Finset.union_sdiff_cancel_left hRS] using hS) hn
  have hfeeS := fee_subset_average ends w S (R ∪ S) n hw Finset.subset_union_right
    hRSconn (fun e he => hRSerase e (Finset.mem_sdiff.mp he).1)
    (by simpa [Finset.union_sdiff_cancel_right hRS] using hR) hn
  rw [Finset.union_sdiff_cancel_left hPQ] at hfeeP
  rw [Finset.union_sdiff_cancel_right hPQ] at hfeeQ
  rw [Finset.union_sdiff_cancel_left hRS] at hfeeR
  rw [Finset.union_sdiff_cancel_right hRS] at hfeeS
  nlinarith

#print axioms RailBridge.fee_subset_average
#print axioms RailBridge.four_choice_fee

end

end RailBridge
