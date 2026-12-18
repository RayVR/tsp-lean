import BranchCount

/-!
# Short terminal directions

A terminal direction from a split cell has one positive split distance.
Its rooted split multiplicity bounds that distance.
-/

namespace HalfCuts

open Finset

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private theorem across_eq_zero_of_length_zero
    {L : Multiset (Finset V)} {S : Finset V} {a b : V}
    (hS : S ∈ L) (h0 : lengthSum L a b = 0) : across S a b = 0 := by
  obtain ⟨M, rfl⟩ := Multiset.exists_cons_of_mem hS
  rw [lengthSum_cons] at h0
  omega

omit [Fintype V] in
private theorem sum_indicator_eq_count
    (L : Multiset (Finset V)) (T : Finset V) :
    (L.map fun S => if S = T then 1 else 0).sum = L.count T := by
  induction L using Multiset.induction_on with
  | empty => simp
  | @cons S L ih =>
      by_cases hST : S = T
      · subst S
        simp [ih, Nat.add_comm]
      · have hTS : T ≠ S := Ne.symm hST
        simp [Multiset.count_cons, hST, hTS, ih]

/-- The split multiplicity bound also bounds the length of each terminal direction. -/
theorem short_direction {L : Multiset (Finset V)} {r : V} {k : ℕ}
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (hcount : ∀ S, L.count S < k)
    {B T : Finset V} (hB : B ∈ splitCells L)
    (hT : T ∈ cellDirs L B) (hterminal : T ∈ terminalSides L) :
    ∀ w ∈ B, ∀ i ∈ T,
      0 < lengthSum L w i ∧ lengthSum L w i < k := by
  intro w hw i hi
  have hTm := mem_cellDirs.mp hT
  have hterm := mem_terminalSides.mp hterminal
  have hTiB : i ∉ B := fun hiB => disjoint_left.mp hTm.2.1 hi hiB
  have hwT : w ∉ T := fun hwT => disjoint_left.mp hTm.2.1 hwT hw
  have horient (S : Finset V) (hSL : S ∈ L) (hsep : across S w i = 1) :
      (i ∈ S ∧ S = T) ∨ (i ∉ S ∧ Sᶜ = T) := by
    have hSside : S ∈ splitSides L :=
      mem_union_left _ (Multiset.mem_toFinset.mpr hSL)
    have hScside : Sᶜ ∈ splitSides L := compl_mem_splitSides.mpr hSside
    by_cases hiS : i ∈ S
    · have hwS : w ∉ S := by
        by_contra hwS
        simp [across, hiS, hwS] at hsep
      have hSB : Disjoint S B := by
        rcases splitSide_cell_uniform hB hSside with hBS | hBS
        · exact (hwS (hBS hw)).elim
        · exact hBS.symm
      have hTS : T ⊆ S := by
        intro t ht
        by_contra htS
        have hz := across_eq_zero_of_length_zero hSL (hterm.2.2 i hi t ht)
        simp [across, hiS, htS] at hz
      have hST : S ⊆ T := hTm.2.2 S hSside hSB hTS
      exact Or.inl ⟨hiS, Subset.antisymm hST hTS⟩
    · have hwS : w ∈ S := by
        by_contra hwS
        simp [across, hiS, hwS] at hsep
      have hBS : B ⊆ S := by
        rcases splitSide_cell_uniform hB hSside with hBS | hBS
        · exact hBS
        · exact (disjoint_left.mp hBS hw hwS).elim
      have hScB : Disjoint Sᶜ B := disjoint_left.mpr fun v hvSc hvB =>
        (mem_compl.mp hvSc) (hBS hvB)
      have hTSc : T ⊆ Sᶜ := by
        intro t ht
        apply mem_compl.mpr
        intro htS
        have hz := across_eq_zero_of_length_zero hSL (hterm.2.2 i hi t ht)
        simp [across, hiS, htS] at hz
      have hScT : Sᶜ ⊆ T := hTm.2.2 Sᶜ hScside hScB hTSc
      exact Or.inr ⟨hiS, Subset.antisymm hScT hTSc⟩
  rcases splitSide_mem_or_compl_mem hterm.1 with hTL | hTcL
  · have hsep_eq (S : Finset V) (hSL : S ∈ L) (hsep : across S w i = 1) :
        S = T := by
      rcases horient S hSL hsep with h | h
      · exact h.2
      · have hrT : r ∉ T := (hm T hTL).2
        have hSTc : S = Tᶜ := by
          rw [← h.2]
          simp
        have hrS : r ∈ S := hSTc.symm ▸ Finset.mem_compl.mpr hrT
        exact ((hm S hSL).2 hrS).elim
    have hmap : L.map (fun S => across S w i) =
        L.map (fun S => if S = T then 1 else 0) := by
      apply Multiset.map_congr rfl
      intro S hSL
      by_cases hsep : across S w i = 1
      · rw [hsep, if_pos (hsep_eq S hSL hsep)]
      · have hz : across S w i = 0 := by
          unfold across at hsep ⊢
          by_cases hwS : w ∈ S <;> by_cases hiS : i ∈ S <;> simp_all
        rw [hz, if_neg]
        exact fun hST => hsep (hST.symm ▸ by simp [across, hwT, hi])
    have hlen : lengthSum L w i = L.count T := by
      unfold lengthSum
      rw [hmap]
      exact sum_indicator_eq_count L T
    rw [hlen]
    exact ⟨Multiset.count_pos.mpr hTL, hcount T⟩
  · have hsep_eq (S : Finset V) (hSL : S ∈ L) (hsep : across S w i = 1) :
        S = Tᶜ := by
      rcases horient S hSL hsep with h | h
      · have hrTc : r ∉ Tᶜ := (hm Tᶜ hTcL).2
        have hrT : r ∈ T := by simpa using Finset.mem_compl.mpr hrTc
        exact ((hm S hSL).2 (h.2.symm ▸ hrT)).elim
      · rw [← h.2]
        simp
    have hmap : L.map (fun S => across S w i) =
        L.map (fun S => if S = Tᶜ then 1 else 0) := by
      apply Multiset.map_congr rfl
      intro S hSL
      by_cases hsep : across S w i = 1
      · rw [hsep, if_pos (hsep_eq S hSL hsep)]
      · have hz : across S w i = 0 := by
          unfold across at hsep ⊢
          by_cases hwS : w ∈ S <;> by_cases hiS : i ∈ S <;> simp_all
        rw [hz, if_neg]
        exact fun hST => hsep (hST.symm ▸ by simp [across, hwT, hi])
    have hlen : lengthSum L w i = L.count Tᶜ := by
      unfold lengthSum
      rw [hmap]
      exact sum_indicator_eq_count L Tᶜ
    rw [hlen]
    exact ⟨Multiset.count_pos.mpr hTcL, hcount Tᶜ⟩

#print axioms short_direction

end

end HalfCuts
