import EvenComponents

/-!
# Deletions on two-edge cuts between two terminals

Take edges that each occur in a two-edge cut between the same terminals.
If deletion disconnects the graph, some set of at most two deletions suffices.
-/

namespace RailBridge.Uniform
open Finset
open scoped symmDiff
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {x y : V} {D : Finset E}

omit [Fintype V] in
private theorem cut_xor (g : E → V × V) (A B : Finset V) :
    border g (A ∆ B) = border g A ∆ border g B := by
  ext e
  simp only [mem_symmDiff, mem_border]
  tauto

omit [Fintype V] in
private theorem cut_inter (g : E → V × V) (A B : Finset V) :
    border g (A ∩ B) ⊆ border g A ∪ border g B := by
  intro e he
  simp only [mem_union, mem_border, mem_inter] at he ⊢
  tauto

omit [Fintype V] in
/-- Cancel the second edge of a pair if it belongs to the cut. -/
private theorem cancel_edge {X Z : Finset V} {i j : E} {A : Finset E}
    (hy : y ∉ X) (hX : border g X = {i,j}) (hi : i ∈ A)
    (hz : y ∉ Z) (hZ : border g Z ⊆ insert j A) :
    ∃ W : Finset V, y ∉ W ∧ border g W ⊆ A ∧ (Z = W ∨ Z = W ∆ X) := by
  by_cases hj : j ∈ border g Z
  · refine ⟨Z ∆ X, by simp [mem_symmDiff,hy,hz], ?_, .inr (by simp)⟩
    rw [cut_xor,hX]
    intro e he
    rcases mem_symmDiff.mp he with ⟨h,h'⟩|⟨h,h'⟩
    · rcases mem_insert.mp (hZ h) with rfl|h₀
      · simp at h'
      · exact h₀
    · simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl
      · exact hi
      · exact (h' hj).elim
  · refine ⟨Z,hz,?_,.inl rfl⟩
    intro e he
    rcases mem_insert.mp (hZ he) with rfl|h
    · contradiction
    · exact h

private theorem empty_pair_cut
    (h : ∀ U : Finset V, U.Nonempty → U ≠ univ → border g U ⊆ D → 2 < (border g U).card)
    {e f : E} (he : e ∈ D) (hf : f ∈ D) {U : Finset V} (hy : y ∉ U)
    (hu : border g U ⊆ {e,f}) : U = ∅ := by
  by_contra hn
  have hn' : U ≠ univ := by rintro rfl; simp at hy
  have hd : ({e,f} : Finset E) ⊆ D := insert_subset he (singleton_subset_iff.mpr hf)
  have hlt := h U (nonempty_iff_ne_empty.mpr hn) hn' (hu.trans hd)
  have hu' := card_le_card hu
  have hc : ({e,f} : Finset E).card ≤ 2 := by
    by_cases hs : e = f
    · simp [hs]
    · exact (card_pair hs).le
  omega

/-- Two cuts from different classes have nested shores at the first terminal. -/
private theorem pair_nested
    (h : ∀ U : Finset V, U.Nonempty → U ≠ univ → border g U ⊆ D → 2 < (border g U).card)
    {e f i j : E} (he : e ∈ D) (hf : f ∈ D)
    {X Y : Finset V} (hx : x ∈ X) (hy : y ∉ X) (hX : border g X = {e,i})
    (hx' : x ∈ Y) (hy' : y ∉ Y) (hY : border g Y = {f,j}) : X ⊆ Y ∨ Y ⊆ X := by
  have hZ : border g (X ∩ Y) ⊆ insert i (insert j {e,f}) := by
    refine (cut_inter g X Y).trans ?_
    rw [hX,hY]
    intro a ha
    simp only [mem_union, mem_insert, mem_singleton] at *
    tauto
  obtain ⟨Z,hz,hZ,h₁⟩ := cancel_edge hy hX (by simp) (by simp [hy]) hZ
  obtain ⟨W,hw,hW,h₂⟩ := cancel_edge hy' hY (by simp) hz hZ
  have h₃ := empty_pair_cut h he hf hw hW
  subst W
  have hem (A : Finset V) : (∅ : Finset V) ∆ A = A := bot_symmDiff _
  simp only [hem] at h₂
  rcases h₂ with rfl|rfl <;> rcases h₁ with h₁|h₁ <;> try rw [hem] at h₁
  · have := mem_inter.mpr ⟨hx,hx'⟩
    rw [h₁] at this
    contradiction
  · exact .inl (inter_eq_left.mp h₁)
  · exact .inr (inter_eq_right.mp h₁)
  · have ht := mem_inter.mpr ⟨hx,hx'⟩
    rw [h₁] at ht
    simp [mem_symmDiff,hx,hx'] at ht

omit [Fintype V] [DecidableEq E] in
private theorem both_inside {a : E} {W Y : Finset V} (h : W ⊆ Y)
    (hw : a ∈ border g W) (hy : a ∉ border g Y) :
    (g a).1 ∈ Y ∧ (g a).2 ∈ Y := by
  have ht := not_not.mp (mt mem_border.mpr hy)
  by_cases hm : (g a).1 ∈ Y
  · exact ⟨hm,ht.mp hm⟩
  exact (mem_border.mp hw (iff_of_false (mt (@h (g a).1) hm)
    (mt (@h (g a).2) (mt ht.mpr hm)))).elim

/-- Suppose each deleted edge belongs to a two-edge cut between fixed terminals.
Then connectivity after all deletions follows from the tests on cuts of size at most two. -/
theorem terminal_deletions (g : E → V × V) (x y : V) (D : Finset E)
    (hp : ∀ e ∈ D, ∃ X : Finset V, ∃ i, x ∈ X ∧ y ∉ X ∧ border g X = {e,i})
    (h : ∀ U : Finset V, U.Nonempty → U ≠ univ → border g U ⊆ D → 2 < (border g U).card) :
    Connected g Dᶜ := by
  intro F hF
  let U := univ.filter fun v => F v ≠ F y
  have hyU : y ∉ U := by simp [U]
  have hs : border g U ⊆ D := by
    intro e he
    by_contra hd
    exact mem_border.mp he (by simp [U,hF e (mem_compl.mpr hd)])
  suffices hU : U = ∅ by
    have hc (v : V) : F v = F y := by
      by_contra hn
      have : v ∈ U := by simp [U,hn]
      rw [hU] at this
      contradiction
    exact fun v w => (hc v).trans (hc w).symm
  by_contra hn
  have hc := h U (nonempty_iff_ne_empty.mpr hn) (by rintro he; simp [he] at hyU) hs
  have hn' : (border g U).Nonempty := card_pos.mp (by omega)
  letI : Nonempty E := ⟨hn'.choose⟩
  choose! X i hX using hp
  have hout (a) (ha : a ∈ D) : i a ∉ D := by
    intro hi
    obtain ⟨hx,hy,hb⟩ := hX a ha
    have : X a = ∅ := empty_pair_cut h ha hi hy (by rw [hb])
    simp [this] at hx
  have hle {a b} (ha : a ∈ D) (hb : b ∈ D) (hle : (X a).card ≤ (X b).card) :
      X a ⊆ X b := by
    obtain ⟨hx,hy,hA⟩ := hX a ha
    obtain ⟨hx',hy',hB⟩ := hX b hb
    rcases pair_nested h ha hb hx hy hA hx' hy' hB with h₁|h₂
    · exact h₁
    · rw [eq_of_subset_of_card_le h₂ hle]
  -- Take the second shore. Only the first deleted edge can cross inside it.
  obtain ⟨e,he,hemin⟩ := exists_min_image (border g U) (fun a => (X a).card) hn'
  obtain ⟨j,hj,hje⟩ := exists_mem_ne (show 1 < (border g U).card by omega) e
  obtain ⟨f,hf,hfmin⟩ := exists_min_image ((border g U).erase e) (fun a => (X a).card)
    ⟨j,mem_erase.mpr ⟨hje,hj⟩⟩
  obtain ⟨hne,hf⟩ := mem_erase.mp hf
  obtain ⟨_,hy,hb⟩ := hX f (hs hf)
  have heD := hs he
  have hfD := hs hf
  have hsmall : border g (U ∩ X f) ⊆ insert (i f) {e,f} := by
    intro a ha
    by_cases hb' : a ∈ border g (X f)
    · rw [hb] at hb'
      simp only [mem_insert,mem_singleton] at hb' ⊢
      tauto
    have haU := (mem_union.mp (cut_inter g U (X f) ha)).resolve_right hb'
    by_cases hae : a = e
    · simp [hae]
    have hfa := hle hfD (hs haU) (hfmin a (mem_erase.mpr ⟨hae,haU⟩))
    have haX : a ∈ border g (X a) := by rw [(hX a (hs haU)).2.2]; simp
    have ⟨hl,hr⟩ := both_inside inter_subset_right ha hb'
    exact (mem_border.mp haX (iff_of_true (hfa hl) (hfa hr))).elim
  have hen : e ∉ border g (X f) := by
    rw [hb]
    simp [hne.symm,show e ≠ i f from fun h' => hout f hfD (h' ▸ heD)]
  have hin : e ∈ border g (U ∩ X f) := by
    have hem : e ∈ border g (X e) := by rw [(hX e heD).2.2]; simp
    obtain ⟨hl,hr⟩ := both_inside (hle heD hfD (hemin f hf)) hem hen
    simpa only [mem_border,mem_inter,hl,hr,and_true] using mem_border.mp he
  obtain ⟨W,hw,hW,hrel⟩ := cancel_edge hy hb (by simp) (by simp [hy]) hsmall
  have hzero := empty_pair_cut h heD hfD hw hW
  subst W
  rcases hrel with h₁|h₁
  · rw [h₁] at hin
    simp at hin
  · rw [h₁,show (∅ : Finset V) ∆ X f = X f from bot_symmDiff _] at hin
    contradiction

#print axioms terminal_deletions

end
end RailBridge.Uniform
