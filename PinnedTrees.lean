import LevelFour
import ExchangeForest

/-!
# Two disjoint trees after deletion of the root

Reserve up to two edges for one tree. A free edge between distinct
vertices gives a strict rank bound on the other edges.
-/

namespace RailBridge.Paired
open Finset Uniform
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → Option V × Option V}

private theorem strict_interior_rank (hg : Quartic g) (h6 : SixCuts g) (o : V)
    {B : Finset E} (hb : B.Nonempty) {d : E} (hd : d ∉ B)
    (hne : (interior g o d).1 ≠ (interior g o d).2) :
    2 * repairRank (interior g o) ∅ B < B.card := by
  letI : Nonempty V := ⟨o⟩
  let G := interior g o
  let Q := clusters G (univ \ B) univ
  have hq : Q.parts.card = repairRank G ∅ B + 1 := by
    simpa [Q,compl_eq_univ_sdiff] using parts_repair (interior_connected hg o) ∅ B
  by_cases hz : repairRank G ∅ B = 0
  · rw [hz]
    simpa using card_pos.mpr hb
  let A := Q.part (G d).1
  have ha : A ∈ Q.parts := Q.part_mem.mpr (mem_univ _)
  have ha₁ : (G d).1 ∈ A := Q.mem_part_self.mpr (mem_univ _)
  have ha₂ : (G d).2 ∈ A := by
    by_contra hh
    exact hd (component_border ha (mem_border.mpr fun he => hh (he.mp ha₁)))
  have hl : 1 < A.card := one_lt_card.mpr ⟨_,ha₁,_,ha₂,hne⟩
  have hu : Aᶜ.Nonempty := by
    obtain ⟨Z,hZ⟩ := card_pos.mp (show 0 < (Q.parts.erase A).card by
      rw [card_erase_of_mem ha]; omega)
    obtain ⟨hne',hz'⟩ := mem_erase.mp hZ
    obtain ⟨v,hv⟩ := Q.nonempty_of_mem_parts hz'
    exact ⟨v,mem_compl.mpr (disjoint_left.mp (Q.disjoint hz' ha hne') hv)⟩
  have hsum : (∑ _A ∈ Q.parts, 4) < ∑ X ∈ Q.parts, (border g (X.image some)).card :=
    sum_lt_sum (fun _ h => part_four hg (Q.nonempty_of_mem_parts h))
      ⟨A,ha,lt_of_lt_of_le (by decide : 4 < 6)
        (large_shore h6 (Q.nonempty_of_mem_parts ha) hu hl.ne')⟩
  have ht := hsum.trans_le (interior_partition_boundary hg o B)
  rw [sum_const,smul_eq_mul,hq] at ht
  change 2 * repairRank G ∅ B < B.card
  omega

/-- The first tree avoids the prescribed edges. Its complement stays
connected. Every edge of the tree separates its two ends on deletion. -/
theorem pinned_tree (hg : Quartic g) (h6 : SixCuts g)
    (hn : 4 ≤ Fintype.card (Option V)) (o : V) {K : Finset E} (hk : K.card ≤ 2) :
    ∃ T, Connected (interior g o) T ∧ Connected (interior g o) Tᶜ ∧
      Disjoint T K ∧ ∀ d ∈ T, ¬ Spans (interior g o) (T.erase d) {d} := by
  letI : Nonempty V := ⟨o⟩
  let G := interior g o
  have hall := interior_connected hg o
  let S : Bool → Finset E := fun i => if i then K else ∅
  let b : E → ℕ := fun a => if a ∈ K then 0 else 1
  have hp : ∃ F : Bool → Finset E, (∀ i, Connected G (S i ∪ F i)) ∧
      ∀ e, copies F e ≤ b e := by
    apply (repair_counts_iff (g := fun _ : Bool => G) (fun _ => hall)).mp
    intro P f hf
    let B := P \ K
    have hsum : ∑ e ∈ P, b e = B.card := by
      have h : b = fun a => if a ∉ K then 1 else 0 := by funext a; simp [b,ite_not]
      rw [h,sum_boole,show B = P.filter (· ∉ K) by ext; simp [B]]
      simp
    have half (Z : Finset E) : 2 * repairRank G ∅ Z ≤ Z.card := by
      exact_mod_cast interior_rank_half hg o Z
    have hB := half B
    have ht : (univ.image (f true)).card - 1 ≤ repairRank G ∅ B := by
      apply labels_le_repair_rank hall
      intro a ha
      apply hf true
      simp [B] at ha
      simp [S]
      tauto
    rw [Fintype.sum_bool,hsum]
    by_cases he : ∀ a ∈ K, f false (G a).1 = f false (G a).2
    · have hh : (univ.image (f false)).card - 1 ≤ repairRank G ∅ B := by
        apply labels_le_repair_rank hall
        intro a ha
        by_cases hz : a ∈ K
        · exact he a hz
        exact hf false a (.inr fun h => ha.resolve_left (by simp) (mem_sdiff.mpr ⟨h,hz⟩))
      omega
    push_neg at he
    obtain ⟨d,hd,hne⟩ := he
    have hb : B.Nonempty := by
      refine Classical.byContradiction fun hz => ?_
      let U := univ.filter fun v => f false v = f false (G d).1
      have hu : U.Nonempty := ⟨(G d).1,by simp [U]⟩
      have hv : Uᶜ.Nonempty := ⟨(G d).2,by simp [U,Ne.symm hne]⟩
      have hsub : border G U ⊆ K := by
        intro a ha
        by_contra h'
        have hh := hf false a (.inr fun h => hz ⟨a,mem_sdiff.mpr ⟨h,h'⟩⟩)
        exact (mem_border.mp ha) (by simp [U,hh])
      have := (interior_three hg h6 (h6.simple hg hn) o U hu hv).trans (card_le_card hsub)
      omega
    have hs : 2 * repairRank G ∅ B < B.card := strict_interior_rank hg h6 o hb
      (fun h => (mem_sdiff.mp h).2 hd) (fun h => hne (congrArg (f false) h))
    have hh : (univ.image (f false)).card - 1 ≤ repairRank G ∅ P :=
      labels_le_repair_rank hall _ (hf false)
    have hu := half P
    have hsub : P ⊆ B ∪ K := fun a ha => by simp [B,ha]
    have := (card_le_card hsub).trans (card_union_le B K)
    omega
  obtain ⟨F,hF,hcap⟩ := hp
  obtain ⟨T,ht,hs,he,_⟩ := extension_forest hall ∅ (F false)
  simp only [empty_union] at hs he
  have hc : Connected G (F false) := by simpa [S] using hF false
  refine ⟨T,fun f hf => hc f (hs f hf),connected_mono (hF true) ?_,?_,he⟩
  · intro d hd
    refine mem_compl.mpr fun h => ?_
    have hh := hcap d
    have hd' := ht h
    simp [S] at hd
    rw [copies,Fintype.sum_bool] at hh
    rcases hd with hK|hF'
    · simp [b,hK,hd'] at hh
    simp [b,hF',hd'] at hh
    split at hh <;> omega
  · refine disjoint_left.mpr fun d hd hk' => ?_
    have hh := hcap d
    rw [copies,Fintype.sum_bool] at hh
    simp [b,ht hd,hk'] at hh

#print axioms pinned_tree

end
end RailBridge.Paired
