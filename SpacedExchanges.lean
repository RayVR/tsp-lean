import PathExchanges

/-!
# Assign rows to disjoint exchanges on a path

Reserve both ends first. Each interior position then excludes at most two
earlier positions. A single interior position needs no such allowance.
-/

namespace RailBridge.Subdivision.Triangles

open Finset

variable {J : Type} [DecidableEq J]

private theorem interior_slots (n t : ℕ) (E : ℕ → Finset J)
    (h : ∀ a < n, (if n = 1 then t else 3*t) ≤ (E a).card) :
    ∃ F : ℕ → Finset J, (∀ a < n, F a ⊆ E a ∧ (F a).card = t) ∧
      ∀ a b, a < b → b < n → ∀ j ∈ F a, j ∈ F b → a+3 ≤ b := by
  induction n with
  | zero => exact ⟨fun _ => ∅,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨G,hG,hsep⟩ := ih (fun a ha => by
      have := h a (by omega)
      split_ifs at this ⊢ <;> omega)
    let S := if n = 0 then ∅ else G (n-1) ∪ G (n-2)
    have hc : t ≤ (E n \ S).card := by
      have hh := h n (by omega)
      have hd : (E n).card ≤ (E n \ S).card + S.card := card_le_card_sdiff_add_card
      by_cases hn : n = 0
      · simp [S,hn] at hh hd ⊢
        exact hh
      have hS : S.card ≤ 2*t := by
        rw [show S = _ from if_neg hn]
        exact (card_union_le _ _).trans (by
          rw [(hG (n-1) (by omega)).2,(hG (n-2) (by omega)).2,two_mul])
      rw [if_neg (by omega)] at hh
      omega
    obtain ⟨T,hT,ht⟩ := exists_subset_card_eq hc
    let F (a) := if a = n then T else G a
    refine ⟨F,?_,?_⟩
    · intro a ha
      by_cases he : a = n
      · subst a
        rw [show F n = T from if_pos rfl]
        exact ⟨hT.trans sdiff_subset,ht⟩
      simpa [F,he] using hG a (by omega)
    intro a b hab hb j ha hj
    rw [show F a = G a from if_neg (by omega)] at ha
    by_cases he : b = n
    · subst b
      rw [show F n = T from if_pos rfl] at hj
      have hnot := (mem_sdiff.mp (hT hj)).2
      by_contra! hlt
      apply hnot
      unfold S
      rw [if_neg (by omega),mem_union]
      rcases (show a = n-1 ∨ a = n-2 by omega) with he | he
      · exact .inl (he ▸ ha)
      · exact .inr (he ▸ ha)
    rw [show F b = G b from if_neg he] at hj
    exact hsep a b hab (by omega) j ha hj

/-- The two ends can have different counts. At distance three or more
the two sets of rows can overlap. -/
theorem spaced_rows (n t l r : ℕ) (E : ℕ → Finset J)
    (hl : l ≤ (E 0).card) (hu : r ≤ (E (n+1)).card)
    (hb : n < 2 → l+r ≤ (E 0 ∪ E (n+1)).card)
    (hi : ∀ a, 1 ≤ a → a ≤ n → (if n = 1 then t else 3*t) + l+r ≤ (E a).card) :
    ∃ F : ℕ → Finset J, (∀ a < n+2, F a ⊆ E a ∧
        (F a).card = if a = 0 then l else if a = n+1 then r else t) ∧
      ∀ j, Spaced ((range (n+2)).filter fun a => j ∈ F a) := by
  obtain ⟨U,hU,huc,havoid⟩ := select_outside (E 0) hu
  have hd := card_sdiff_add_card_inter (E 0) U
  rw [inter_comm] at hd
  have he := card_sdiff_add_card_inter (E (n+1)) (E 0)
  rw [inter_comm] at he
  have := card_union_add_card_inter (E 0) (E (n+1))
  have hlow : ∃ L ⊆ E 0, L.card = l ∧ (n < 2 → Disjoint L U) := by
    by_cases h : n < 2
    · obtain ⟨L,hL,hlc⟩ := exists_subset_card_eq (show l ≤ (E 0 \ U).card by omega)
      exact ⟨L,hL.trans sdiff_subset,hlc,fun _ => disjoint_left.mpr fun _ ha =>
        (mem_sdiff.mp (hL ha)).2⟩
    obtain ⟨L,hL,hlc⟩ := exists_subset_card_eq hl
    exact ⟨L,hL,hlc,fun hn => (h hn).elim⟩
  obtain ⟨L,hL,hlc,hdis⟩ := hlow
  let S := L ∪ U
  have hS : S.card ≤ l+r := (card_union_le L U).trans (by rw [hlc,huc])
  have hcap (a) (ha : a < n) :
      (if n = 1 then t else 3*t) ≤ (E (a+1) \ S).card := by
    have he := hi (a+1) (by omega) (by omega)
    have := show (E (a+1)).card ≤ (E (a+1) \ S).card + S.card from card_le_card_sdiff_add_card
    split_ifs at he ⊢ <;> omega
  obtain ⟨G,hG,hsep⟩ := interior_slots n t _ hcap
  let F (a) := if a = 0 then L else if a = n+1 then U else G (a-1)
  have h0 : F 0 = L := if_pos rfl
  have htop : F (n+1) = U := by simp [F]
  have hmid (a) (ha : 0 < a) (hb : a ≤ n) : F a = G (a-1) :=
    (if_neg (by omega : a ≠ 0)).trans (if_neg (by omega : a ≠ n+1))
  have hout (a) (ha : 0 < a) (hb : a ≤ n) {j : J} (hj : j ∈ F a) : j ∉ S := by
    rw [hmid a ha hb] at hj
    exact (mem_sdiff.mp ((hG (a-1) (by omega)).1 hj)).2
  refine ⟨F,?_,?_⟩
  · intro a ha
    by_cases he : a = 0
    · subst a
      rw [h0,if_pos rfl]
      exact ⟨hL,hlc⟩
    rw [if_neg he]
    by_cases ht : a = n+1
    · subst a
      rw [htop,if_pos rfl]
      exact ⟨hU,huc⟩
    rw [hmid a (by omega) (by omega),if_neg ht]
    obtain ⟨hs,hc⟩ := hG (a-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ a)] at hs
    exact ⟨hs.trans sdiff_subset,hc⟩
  intro j a ha b hb hab
  simp only [mem_filter,mem_range] at ha hb
  by_cases he : a = 0
  · subst a
    rw [h0] at ha
    by_cases ht : b = n+1
    · subst b
      rw [htop] at hb
      by_contra! hlt
      exact disjoint_left.mp (hdis (by omega)) ha.2 hb.2
    exact (hout b (by omega) (by omega) hb.2 (mem_union_left _ ha.2)).elim
  by_cases ht : b = n+1
  · subst b
    rw [htop] at hb
    exact (hout a (by omega) (by omega) ha.2 (mem_union_right _ hb.2)).elim
  rw [hmid a (by omega) (by omega)] at ha
  rw [hmid b (by omega) (by omega)] at hb
  have := hsep (a-1) (b-1) (by omega) (by omega) j ha.2 hb.2
  omega

#print axioms spaced_rows

end RailBridge.Subdivision.Triangles
