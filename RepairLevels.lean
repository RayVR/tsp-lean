import RepairLaw
import LevelPrices

/-!
# Each minimum common repair minimizes the count above every price level

Remove an unnecessary paid edge for one color after contraction of the
cheaper edges. Restoring connectivity needs at most one cheaper edge.
The other color already contains the removed edge.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [Fintype E] [DecidableEq E] {g : E → V × V}
    {H P : Finset E} {w : E → ℝ} {x : E → Bool}

/-- The repairs from the other color suffice for each color. -/
theorem opposite_repair (h : ∀ b, Connected g (color x b ∪ H)) (b : Bool) :
    Connected g (color x b ∪ (H \ color x b)) := by
  apply connected_mono (h b)
  intro e he
  simp only [mem_union,mem_sdiff] at he ⊢
  tauto

theorem repair_rank_pair_le (hall : Connected g univ)
    (h : ∀ b, Connected g (color x b ∪ H)) (P : Finset E) :
    (∑ b, repairRank g (color x b) P) ≤ (H ∩ P).card := by
  have hu : ((H \ color x true) ∩ P) ∪ ((H \ color x false) ∩ P) = H ∩ P := by
    ext e
    cases he : x e <;> simp [color,he]
  have hd : Disjoint ((H \ color x true) ∩ P) ((H \ color x false) ∩ P) := by
    apply disjoint_left.mpr
    intro e
    cases he : x e <;> simp [color,he]
  rw [Fintype.sum_bool,← hu,card_union_of_disjoint hd]
  exact Nat.add_le_add (repair_rank_le hall (opposite_repair h true) _)
    (repair_rank_le hall (opposite_repair h false) _)

/-- Each paid repair edge is necessary for the opposite color, even with
all edges at or below the threshold available. -/
theorem minimum_essential {l : ℝ} (hl : 0 ≤ l)
    (hp : ∀ e, e ∈ P ↔ l < w e)
    (h : ∀ b, Connected g (color x b ∪ H))
    (hmin : ∀ D, (∀ b, Connected g (color x b ∪ D)) → (∑ d ∈ H, w d) ≤ ∑ d ∈ D, w d)
    {b : Bool} {e : E} (he : e ∈ H) (hep : e ∈ P) (heb : e ∉ color x b) :
    ¬ Connected g ((color x b ∪ H.erase e) ∪ Pᶜ) := by
  intro hF
  let Y := color x b ∪ H.erase e
  have hc : Connected g (insert e Y) := by
    simpa [Y,← union_insert,insert_erase he] using h b
  have hother (D : Finset E) (hd : H.erase e ⊆ D) (hD : Connected g (color x b ∪ D)) :
      ∀ c, Connected g (color x c ∪ D) := by
    intro c
    by_cases hbc : b = c
    · exact hbc ▸ hD
    have hec : e ∈ color x c := by
      cases b <;> cases c <;> cases hx : x e <;> simp_all only
        [color,mem_filter,mem_univ,true_and,hx,not_true_eq_false,Bool.false_eq_true,
          Bool.true_eq_false,not_false_eq_true,ne_eq]
    apply connected_mono (h c)
    intro d h₁
    rcases mem_union.mp h₁ with h₂|h₂
    · exact mem_union_left _ h₂
    by_cases heq : d = e
    · exact mem_union_left _ (heq.symm ▸ hec)
    exact mem_union_right _ (hd (mem_erase.mpr ⟨heq,h₂⟩))
  have hle := (hp e).mp hep
  have hsum := sum_erase_add H w he
  have hY : ¬ Connected g Y := by
    intro hY
    have := hmin _ (hother _ (Subset.refl _) hY)
    linarith
  obtain ⟨d,hd,_,_,hdc⟩ := transfer_edge (G := ∅) (Subset.refl Y) hF
    (by simpa using hc : Connected g (insert e Y ∪ ∅)) (by simpa)
  rw [union_insert,union_empty] at hdc
  have hn : d ∉ H.erase e := by
    intro h'
    rw [insert_eq_of_mem (show d ∈ Y from mem_union_right _ h')] at hdc
    exact hY hdc
  have hcost := hmin _ (hother (insert d (H.erase e)) (subset_insert _ _) (by
    rwa [union_insert]))
  rw [sum_insert hn] at hcost
  have hdl := le_of_not_gt (mt (hp d).mpr (mem_compl.mp hd))
  linarith

variable [Fintype V] [DecidableEq V] [Nonempty V]

/-- At every threshold a minimum common repair uses exactly the sum of
the two color deficits in edges above the threshold. -/
theorem minimum_repair_level (hall : Connected g univ) {l : ℝ} (hl : 0 ≤ l)
    (hp : ∀ e, e ∈ P ↔ l < w e)
    (h : ∀ b, Connected g (color x b ∪ H))
    (hmin : ∀ D, (∀ b, Connected g (color x b ∪ D)) → (∑ d ∈ H, w d) ≤ ∑ d ∈ D, w d) :
    (∑ b, repairRank g (color x b) P) = (H ∩ P).card := by
  refine le_antisymm (repair_rank_pair_le hall h P) ?_
  have hbound (b : Bool) : ((H \ color x b) ∩ P).card ≤ repairRank g (color x b) P := by
    let Z := color x b ∪ Pᶜ
    have hc : Connected g (Z ∪ H) := connected_mono (h b)
      (union_subset_union subset_union_left (Subset.refl _))
    obtain ⟨K,hK,hcK,f,hf,hcard⟩ := cutFee_small_completion Z H hc
    have hsub : (H \ color x b) ∩ P ⊆ K := by
      intro e he
      obtain ⟨he',hep⟩ := mem_inter.mp he
      obtain ⟨heH,heb⟩ := mem_sdiff.mp he'
      by_contra hn
      apply minimum_essential hl hp h hmin heH hep heb
      apply connected_mono hcK
      intro d hd
      rcases mem_union.mp hd with hd|hd
      · rcases mem_union.mp hd with h'|h'
        · exact mem_union_left _ (mem_union_left _ h')
        exact mem_union_right _ h'
      exact mem_union_left _ (mem_union_right _ (mem_erase.mpr
        ⟨fun h' => hn (h' ▸ hd),(mem_sdiff.mp (hK hd)).1⟩))
    refine (card_le_card hsub).trans (le_trans (b := (univ.image f).card - 1)
      (by omega) (labels_le_repair_rank hall f ?_))
    exact fun d hd => hf d (by simpa [Z] using hd)
  have hu : H ∩ P ⊆ ((H \ color x true) ∩ P) ∪ ((H \ color x false) ∩ P) := by
    intro e he
    cases hx : x e <;> simpa [color,hx] using he
  rw [Fintype.sum_bool]
  exact (card_le_card hu).trans ((card_union_le _ _).trans (Nat.add_le_add
    (hbound true) (hbound false)))

#print axioms minimum_repair_level

end
end RailBridge.Paired
