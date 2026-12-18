import BridgeExchange

namespace RailBridge

open Finset

noncomputable section

variable {V E : Type} [Fintype E] [DecidableEq E]

/-- Minimum number of repairs when the edges of `S ∪ Pᶜ` are free. -/
def repairRank (ends : E → V × V) (S P : Finset E) : ℕ := by
  classical
  exact if h : Connected ends univ then
    (Classical.choose
      (fee_attained (ends := ends) (w := fun _ ↦ (1 : ℝ)) (X := S ∪ Pᶜ) h)).card
  else 0

theorem repairRank_eq_fee {ends : E → V × V} (hall : Connected ends univ) (S P : Finset E) :
    (repairRank ends S P : ℝ) = fee ends (fun _ ↦ 1) (S ∪ Pᶜ) := by
  rw [repairRank, dif_pos hall]
  let F := Classical.choose
    (fee_attained (ends := ends) (w := fun _ ↦ (1 : ℝ)) (X := S ∪ Pᶜ) hall)
  have hF := Classical.choose_spec
    (fee_attained (ends := ends) (w := fun _ ↦ (1 : ℝ)) (X := S ∪ Pᶜ) hall)
  change (F.card : ℝ) = _
  rw [hF.2]
  change (F.card : ℝ) = ∑ _ ∈ F, (1 : ℝ)
  rw [sum_const, nsmul_eq_mul, mul_one]

private theorem repairFeeAntitone {ends : E → V × V}
    (hall : Connected ends univ) {X Y : Finset E} (hXY : X ⊆ Y) :
    fee ends (fun _ ↦ (1 : ℝ)) Y ≤ fee ends (fun _ ↦ 1) X := by
  obtain ⟨F, hF, hcost⟩ :=
    fee_attained (ends := ends) (w := fun _ ↦ (1 : ℝ)) (X := X) hall
  have hFY : Connected ends (Y ∪ F) :=
    connected_mono hF (union_subset_union hXY Subset.rfl)
  exact (fee_le (ends := ends) (w := fun _ ↦ (1 : ℝ)) hall hFY).trans_eq hcost.symm

theorem repairRank_mono {ends : E → V × V} (hall : Connected ends univ)
    (S : Finset E) {P Q : Finset E} (hPQ : P ⊆ Q) :
    repairRank ends S P ≤ repairRank ends S Q := by
  have hbase : S ∪ Qᶜ ⊆ S ∪ Pᶜ := by
    intro e he
    rcases mem_union.mp he with he | he
    · exact mem_union_left _ he
    · apply mem_union_right
      simp only [mem_compl] at he ⊢
      exact fun hp ↦ he (hPQ hp)
  exact_mod_cast calc
    (repairRank ends S P : ℝ) = fee ends (fun _ ↦ 1) (S ∪ Pᶜ) :=
      repairRank_eq_fee hall S P
    _ ≤ fee ends (fun _ ↦ 1) (S ∪ Qᶜ) := repairFeeAntitone hall hbase
    _ = (repairRank ends S Q : ℝ) := (repairRank_eq_fee hall S Q).symm

theorem repairRank_supermodular {ends : E → V × V} (hall : Connected ends univ)
    (S P Q : Finset E) :
    repairRank ends S P + repairRank ends S Q ≤
      repairRank ends S (P ∪ Q) + repairRank ends S (P ∩ Q) := by
  let X := S ∪ (P ∪ Q)ᶜ
  let Y := S ∪ Pᶜ
  have hXY : X ⊆ Y := by
    intro e he
    simp only [X, Y, mem_union, mem_compl] at he ⊢
    tauto
  have hfee := fee_union (ends := ends) (w := fun _ ↦ (1 : ℝ)) hall X Y Qᶜ hXY
  have hXQ : X ∪ Qᶜ = S ∪ Qᶜ := by
    ext e
    simp [X]
    tauto
  have hYQ : Y ∪ Qᶜ = S ∪ (P ∩ Q)ᶜ := by
    ext e
    simp [Y]
  rw [hXQ, hYQ] at hfee
  exact_mod_cast calc
    ((repairRank ends S P + repairRank ends S Q : ℕ) : ℝ) =
        fee ends (fun _ ↦ 1) (S ∪ Pᶜ) + fee ends (fun _ ↦ 1) (S ∪ Qᶜ) := by
          push_cast
          rw [repairRank_eq_fee hall, repairRank_eq_fee hall]
    _ ≤ fee ends (fun _ ↦ 1) (S ∪ (P ∪ Q)ᶜ) +
        fee ends (fun _ ↦ 1) (S ∪ (P ∩ Q)ᶜ) := by
          simpa [X, Y, add_comm] using hfee
    _ = ((repairRank ends S (P ∪ Q) + repairRank ends S (P ∩ Q) : ℕ) : ℝ) := by
          push_cast
          rw [repairRank_eq_fee hall, repairRank_eq_fee hall]

theorem repairRank_eq_zero_iff {ends : E → V × V} (hall : Connected ends univ)
    (S P : Finset E) :
    repairRank ends S P = 0 ↔ Connected ends (S ∪ Pᶜ) := by
  constructor
  · intro hr
    obtain ⟨F, hF, hcost⟩ := fee_attained
      (ends := ends) (w := fun _ ↦ (1 : ℝ)) (X := S ∪ Pᶜ) hall
    have hfee : fee ends (fun _ ↦ (1 : ℝ)) (S ∪ Pᶜ) = 0 := by
      rw [← repairRank_eq_fee hall S P, hr]
      norm_num
    rw [hfee] at hcost
    have hcard : F.card = 0 := by
      have : (F.card : ℝ) = 0 := by simpa using hcost.symm
      exact_mod_cast this
    have hF0 : F = ∅ := card_eq_zero.mp hcard
    simpa [hF0] using hF
  · intro hconn
    apply Nat.cast_injective (R := ℝ)
    rw [repairRank_eq_fee hall S P, fee_zero hconn]
    · norm_num
    · intro e
      norm_num

theorem repairRank_insert {ends : E → V × V} (hall : Connected ends univ)
    (e : E) (S P : Finset E) :
    repairRank ends (insert e S) P = repairRank ends S (P.erase e) := by
  have hbase : insert e S ∪ Pᶜ = S ∪ (P.erase e)ᶜ := by
    ext x
    simp
  apply Nat.cast_injective (R := ℝ)
  rw [repairRank_eq_fee hall, repairRank_eq_fee hall, hbase]

#print axioms repairRank_supermodular
#print axioms repairRank_eq_zero_iff

end

end RailBridge
