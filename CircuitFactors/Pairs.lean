import CircuitFactors.Paths

/-!
# A choice of four or more boundary edges
-/

namespace RailBridge.Paired
open Finset CycleMidpoint Uniform
open scoped Classical
noncomputable section

variable {E : Type} [DecidableEq E]

/-- If a mixed coloring splits no permitted pair, each color class is a clique.
All pairs in the larger class are then available. -/
private theorem full_side {S Z : Finset E} {K : Finset E → Finset E} {ok : Finset E → Prop}
    (ht : ∀ B ⊆ S, B.card = 3 → ∃ D, K D ⊆ B ∧ (K D).card = 2 ∧ ok D)
    (hz : ¬ ∃ D, K D ⊆ S ∧ (K D).card = 2 ∧ ok D ∧ (Z ∩ K D).card = 1)
    {L : Finset E} (hl : L ⊆ S) {c : E} (hc : c ∈ S)
    (hh : ∀ e ∈ L, ¬(e ∈ Z ↔ c ∈ Z)) (Y : Finset E)
    (hy : (Y ∩ L).Nonempty) (hy' : (L \ Y).Nonempty) :
    ∃ D, K D ⊆ S ∧ (K D).card = 2 ∧ ok D ∧ (Y ∩ K D).card = 1 := by
  obtain ⟨a,ha⟩ := hy
  obtain ⟨hay,hal⟩ := mem_inter.mp ha
  obtain ⟨b,hb⟩ := hy'
  obtain ⟨hbl,hby⟩ := mem_sdiff.mp hb
  have hab : a ≠ b := fun heq => hby (heq ▸ hay)
  have hac : a ≠ c := fun heq => hh a hal (by rw [heq])
  have hbc : b ≠ c := fun heq => hh b hbl (by rw [heq])
  have hB : ({a,b,c} : Finset E) ⊆ S := by
    simp [insert_subset_iff,hl hal,hl hbl,hc]
  obtain ⟨D,hd,hk,ho⟩ := ht _ hB (by simp [hab,hac,hbc])
  have hn : (Z ∩ K D).card ≠ 1 := fun h => hz ⟨D,hd.trans hB,hk,ho,h⟩
  have hnc : c ∉ K D := by
    intro h
    have he := card_erase_of_mem h
    rw [hk] at he
    obtain ⟨e,he⟩ := card_eq_one.mp he
    have hel : e ∈ L := by
      have he' : e ∈ (K D).erase c := he.symm ▸ mem_singleton_self _
      have hs := hd (mem_of_mem_erase he')
      simp [ne_of_mem_erase he'] at hs
      exact hs.elim (fun h => h.symm ▸ hal) (fun h => h.symm ▸ hbl)
    have hpair := insert_erase h
    rw [he] at hpair
    apply hn
    rw [← hpair, inter_comm Z, ← filter_mem_eq_inter]
    have := hh e hel
    by_cases hcz : c ∈ Z
    · have hez : e ∉ Z := fun h' => this (iff_of_true h' hcz)
      simp [filter_insert,filter_singleton,hcz,hez]
    have hez : e ∈ Z := Classical.byContradiction fun hh' => this (iff_of_false hh' hcz)
    simp [filter_insert,filter_singleton,hcz,hez]
  have hd' : K D ⊆ {a,b} := by
    intro e he
    have hec : e ≠ c := fun h => hnc (h ▸ he)
    simpa [hec] using hd he
  have heq := eq_of_subset_of_card_le hd' (by rw [hk,card_pair hab])
  refine ⟨D,hd.trans hB,hk,ho,?_⟩
  rw [heq, inter_comm Y, ← filter_mem_eq_inter]
  simp [filter_insert,filter_singleton,hay,hby]

/-- Every triple contains an available pair. One even set of size four or more
therefore suffices for all even boundary colorings. -/
theorem choose_group {S : Finset E} (hs : 6 ≤ S.card) (he : Even S.card)
    {K : Finset E → Finset E} {ok : Finset E → Prop}
    (ht : ∀ B ⊆ S, B.card = 3 → ∃ D, K D ⊆ B ∧ (K D).card = 2 ∧ ok D) :
    ∃ L ⊆ S, Even L.card ∧ 4 ≤ L.card ∧
      ∀ Y : Finset E, Even (Y ∩ S).card → (Y ∩ L).Nonempty → (L \ Y).Nonempty →
        ∃ D, K D ⊆ S ∧ (K D).card = 2 ∧ ok D ∧ (Y ∩ K D).card = 1 := by
  by_cases h : ∀ Y : Finset E, Even (Y ∩ S).card → (Y ∩ S).Nonempty → (S \ Y).Nonempty →
        ∃ D, K D ⊆ S ∧ (K D).card = 2 ∧ ok D ∧ (Y ∩ K D).card = 1
  · exact ⟨S,Subset.refl _,he,by omega,h⟩
  push_neg at h
  obtain ⟨Z,hz,h₁,h₂,hk⟩ := h
  have hbad : ¬ ∃ D, K D ⊆ S ∧ (K D).card = 2 ∧ ok D ∧ (Z ∩ K D).card = 1 := by
    push_neg
    exact hk
  have hc := card_sdiff_add_card_inter S Z
  rw [inter_comm S Z] at hc
  by_cases ha : 4 ≤ (Z ∩ S).card
  · obtain ⟨c,hc⟩ := h₂
    refine ⟨Z ∩ S,inter_subset_right,hz,ha,fun Y _ =>
      full_side ht hbad inter_subset_right (mem_sdiff.mp hc).1 ?_ Y⟩
    exact fun e he h => (mem_sdiff.mp hc).2 (h.mp (mem_inter.mp he).1)
  have hrest : Even (S \ Z).card := by
    rw [← hc,Nat.even_add] at he
    exact he.mpr hz
  obtain ⟨i,hi⟩ := hz
  obtain ⟨c,hc'⟩ := h₁
  refine ⟨S \ Z,sdiff_subset,hrest,by omega,fun Y _ =>
    full_side ht hbad sdiff_subset (mem_inter.mp hc').2 ?_ Y⟩
  exact fun e he h => (mem_sdiff.mp he).2 (h.mpr (mem_inter.mp hc').1)

#print axioms choose_group

end
end RailBridge.Paired
