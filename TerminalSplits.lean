import BranchObstruction

/-!
# Three terminal splits

A laminar split tree that is not a path has three disjoint terminal shores.
The other splits are a laminar family.
-/

namespace HalfCuts
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private def minimalCuts (L : Multiset (Finset V)) : Finset (Finset V) :=
  L.toFinset.filter fun S => ∀ T ∈ L, T ⊆ S → S ⊆ T

private theorem minimalCuts_nonempty (L : Multiset (Finset V))
    (hL : ∃ S, S ∈ L) :
    (minimalCuts L).Nonempty := by
  obtain ⟨S₀, hS₀⟩ := hL
  obtain ⟨S, hS, hmin⟩ := exists_min_image L.toFinset card
    ⟨S₀, Multiset.mem_toFinset.mpr hS₀⟩
  refine ⟨S, mem_filter.mpr ⟨hS, ?_⟩⟩
  intro T hT hTS
  have hcard := hmin T (Multiset.mem_toFinset.mpr hT)
  have heq : T = S := eq_of_subset_of_card_le hTS hcard
  simp [heq]

private theorem contains_minimal (L : Multiset (Finset V))
    (S : Finset V) (hS : S ∈ L) :
    ∃ A ∈ minimalCuts L, A ⊆ S := by
  let F := L.toFinset.filter fun A => A ⊆ S
  have hF : F.Nonempty := ⟨S, mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hS, Subset.rfl⟩⟩
  obtain ⟨A, hA, hmin⟩ := exists_min_image F card hF
  have hAL := Multiset.mem_toFinset.mp (mem_filter.mp hA).1
  refine ⟨A, mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hAL, ?_⟩,
    (mem_filter.mp hA).2⟩
  intro T hT hTA
  have hTF : T ∈ F := mem_filter.mpr
    ⟨Multiset.mem_toFinset.mpr hT, hTA.trans (mem_filter.mp hA).2⟩
  have hcard := hmin T hTF
  have heq : T = A := eq_of_subset_of_card_le hTA hcard
  simp [heq]

private theorem minimal_disjoint (L : Multiset (Finset V))
    (hc : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    {A B : Finset V} (hA : A ∈ minimalCuts L) (hB : B ∈ minimalCuts L)
    (hne : A ≠ B) : Disjoint A B := by
  have ha := mem_filter.mp hA
  have hb := mem_filter.mp hB
  rcases hc A (Multiset.mem_toFinset.mp ha.1) B (Multiset.mem_toFinset.mp hb.1) with h | h | h
  · exact h
  · exact (hne (Subset.antisymm h (hb.2 A (Multiset.mem_toFinset.mp ha.1) h))).elim
  · exact (hne (Subset.antisymm (ha.2 B (Multiset.mem_toFinset.mp hb.1) h) h)).elim

private theorem minimal_terminal (L : Multiset (Finset V))
    (hc : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    {A : Finset V} (hA : A ∈ minimalCuts L) :
    ∀ S ∈ L, A ⊆ S ∨ Disjoint A S := by
  intro S hS
  have ha := mem_filter.mp hA
  rcases hc A (Multiset.mem_toFinset.mp ha.1) S hS with h | h | h
  · exact Or.inr h
  · exact Or.inl h
  · exact Or.inl (ha.2 S hS h)

omit [Fintype V] in
private theorem length_eq_card_of_all_across (L : Multiset (Finset V)) (a b : V)
    (h : ∀ S ∈ L, across S a b = 1) :
    lengthSum L a b = L.card := by
  unfold lengthSum
  rw [Multiset.map_congr rfl (show ∀ S ∈ L, across S a b = (fun _ => 1) S from h)]
  simp

private theorem finish_terminal_splits
    (L : Multiset (Finset V))
    (X Y Z A B C : Finset V)
    (hX : X ∈ L) (hY : Y ∈ L) (hZ : Z ∈ L)
    (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z)
    (hA : large A) (hB : large B) (hC : large C)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (ha : ∀ a b, across X a b = across A a b)
    (hb : ∀ a b, across Y a b = across B a b)
    (hc' : ∀ a b, across Z a b = across C a b)
    (hlarge : ∀ S ∈ L, large S)
    (hlam : ∀ S ∈ L, ∀ T ∈ L, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (hterminal : ∀ S ∈ L,
      (A ⊆ S ∨ Disjoint A S) ∧
      (B ⊆ S ∨ Disjoint B S) ∧
      (C ⊆ S ∨ Disjoint C S)) :
    ∃ (R : Multiset (Finset V)),
      large A ∧ large B ∧ large C ∧ Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      (∀ S ∈ R, large S) ∧
      (∀ S ∈ R, (A ⊆ S ∨ Disjoint A S) ∧
        (B ⊆ S ∨ Disjoint B S) ∧ (C ⊆ S ∨ Disjoint C S)) ∧
      (∀ S ∈ R, ∀ T ∈ R, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S) ∧
      L.card = R.card + 3 ∧
      ∀ a b, lengthSum L a b =
        across A a b + across B a b + across C a b + lengthSum R a b := by
  let K := L.erase X
  have hYK : Y ∈ K := (Multiset.mem_erase_of_ne hXY.symm).mpr hY
  let N := K.erase Y
  have hZN : Z ∈ N := (Multiset.mem_erase_of_ne hYZ.symm).mpr
    ((Multiset.mem_erase_of_ne hXZ.symm).mpr hZ)
  let R := N.erase Z
  have hdecomp : X ::ₘ Y ::ₘ Z ::ₘ R = L := by
    calc
      X ::ₘ Y ::ₘ Z ::ₘ R = X ::ₘ Y ::ₘ N := by
        dsimp [R]
        rw [Multiset.cons_erase hZN]
      _ = X ::ₘ K := by
        dsimp [N]
        rw [Multiset.cons_erase hYK]
      _ = L := by
        dsimp [K]
        rw [Multiset.cons_erase hX]
  have hRL : R ≤ L := by
    rw [← hdecomp]
    exact (Multiset.le_cons_self R Z).trans
      ((Multiset.le_cons_self (Z ::ₘ R) Y).trans
        (Multiset.le_cons_self (Y ::ₘ Z ::ₘ R) X))
  refine ⟨R, hA, hB, hC, hAB, hAC, hBC,
    fun S hS => hlarge S (Multiset.mem_of_le hRL hS),
    fun S hS => hterminal S (Multiset.mem_of_le hRL hS),
    fun S hS T hT => hlam S (Multiset.mem_of_le hRL hS) T (Multiset.mem_of_le hRL hT),
    ?_, ?_⟩
  · have hcard := congrArg Multiset.card hdecomp
    simp only [Multiset.card_cons] at hcard
    omega
  · intro a b
    have hlen := congrArg (fun M => lengthSum M a b) hdecomp
    simp only [lengthSum_cons] at hlen
    rw [ha, hb, hc'] at hlen
    omega

/-- A nonpath laminar family has three disjoint terminal split shores. -/
theorem terminal_splits (r : V) (L : Multiset (Finset V))
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (hl : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    (hd : ∀ a b, lengthSum L a b < L.card)
    (hcard : 3 ≤ L.card) :
    ∃ (A B C : Finset V) (R : Multiset (Finset V)),
      large A ∧ large B ∧ large C ∧ Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      (∀ S ∈ R, large S) ∧
      (∀ S ∈ R, (A ⊆ S ∨ Disjoint A S) ∧
        (B ⊆ S ∨ Disjoint B S) ∧ (C ⊆ S ∨ Disjoint C S)) ∧
      (∀ S ∈ R, ∀ T ∈ R, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S) ∧
      L.card = R.card + 3 ∧
      ∀ a b, lengthSum L a b =
        across A a b + across B a b + across C a b + lengthSum R a b := by
  classical
  have hL : ∃ S, S ∈ L := Multiset.card_pos_iff_exists_mem.mp (by omega)
  let F := minimalCuts L
  have hF : F.Nonempty := minimalCuts_nonempty L hL
  by_cases hthree : 3 ≤ F.card
  · obtain ⟨A, hAF⟩ := hF
    have hErase : 2 ≤ (F.erase A).card := by
      rw [card_erase_of_mem hAF]
      omega
    obtain ⟨B, hBF, C, hCF, hBC⟩ := one_lt_card.mp (by omega : 1 < (F.erase A).card)
    have hB : B ∈ F := mem_of_mem_erase hBF
    have hC : C ∈ F := mem_of_mem_erase hCF
    have hAB : A ≠ B := fun h => not_mem_erase A F (h ▸ hBF)
    have hAC : A ≠ C := fun h => not_mem_erase A F (h ▸ hCF)
    have hAL := Multiset.mem_toFinset.mp (mem_filter.mp hAF).1
    have hBL := Multiset.mem_toFinset.mp (mem_filter.mp hB).1
    have hCL := Multiset.mem_toFinset.mp (mem_filter.mp hC).1
    refine ⟨A, B, C, ?_⟩
    apply finish_terminal_splits L A B C A B C hAL hBL hCL hAB hAC hBC
    · exact (hm A hAL).1
    · exact (hm B hBL).1
    · exact (hm C hCL).1
    · exact minimal_disjoint L hl hAF hB hAB
    · exact minimal_disjoint L hl hAF hC hAC
    · exact minimal_disjoint L hl hB hC hBC
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
    · exact fun S hS => (hm S hS).1
    · exact hl
    · intro S hS
      exact ⟨minimal_terminal L hl hAF S hS,
        minimal_terminal L hl hB S hS, minimal_terminal L hl hC S hS⟩
  have hFcard : F.card = 1 ∨ F.card = 2 := by
    have hp := card_pos.mpr hF
    omega
  rcases hFcard with hOne | hTwo
  · obtain ⟨A, hFA⟩ := card_eq_one.mp hOne
    have hAF : A ∈ F := by simp [hFA]
    obtain ⟨a, ha⟩ := card_pos.mp
      (lt_of_lt_of_le (by decide : 0 < 2) (hm A
        (Multiset.mem_toFinset.mp (mem_filter.mp hAF).1)).1.1)
    have hspan : ∀ S ∈ L, across S a r = 1 := by
      intro S hS
      obtain ⟨B, hBF, hBS⟩ := contains_minimal L S hS
      have hBA : B = A := by
        have hBF' := hBF
        change B ∈ F at hBF'
        rw [hFA] at hBF'
        simpa using hBF'
      subst B
      simp [across, hBS ha, (hm S hS).2]
    exact False.elim ((Nat.ne_of_lt (hd a r))
      (length_eq_card_of_all_across L a r hspan))
  obtain ⟨A, B, hAB, hFAB⟩ := card_eq_two.mp hTwo
  have hAF : A ∈ F := by simp [hFAB]
  have hBF : B ∈ F := by simp [hFAB]
  have hAL := Multiset.mem_toFinset.mp (mem_filter.mp hAF).1
  have hBL := Multiset.mem_toFinset.mp (mem_filter.mp hBF).1
  have hdAB := minimal_disjoint L hl hAF hBF hAB
  let G := L.toFinset.filter fun S => A ⊆ S ∧ B ⊆ S
  by_cases hG : G.Nonempty
  · obtain ⟨D, hDG, hmax⟩ := exists_max_image G card hG
    have hDL := Multiset.mem_toFinset.mp (mem_filter.mp hDG).1
    have hAD : A ⊆ D := (mem_filter.mp hDG).2.1
    have hBD : B ⊆ D := (mem_filter.mp hDG).2.2
    have hDA : D ≠ A := by
      intro h
      subst D
      obtain ⟨b, hb⟩ := card_pos.mp
        (lt_of_lt_of_le (by decide : 0 < 2) (hm B hBL).1.1)
      exact Finset.disjoint_left.mp hdAB (hBD hb) hb
    have hDB : D ≠ B := by
      intro h
      subst D
      obtain ⟨a, ha⟩ := card_pos.mp
        (lt_of_lt_of_le (by decide : 0 < 2) (hm A hAL).1.1)
      exact Finset.disjoint_left.mp hdAB ha (hAD ha)
    have hDterminal : ∀ S ∈ L, Dᶜ ⊆ S ∨ Disjoint Dᶜ S := by
      intro S hS
      obtain ⟨M, hMF, hMS⟩ := contains_minimal L S hS
      have hM : M = A ∨ M = B := by
        have hMF' := hMF
        change M ∈ F at hMF'
        rw [hFAB] at hMF'
        simpa using hMF'
      have hSD : ¬ Disjoint D S := by
        rcases hM with hMA | hMB
        · subst M
          obtain ⟨a, ha⟩ := card_pos.mp
            (lt_of_lt_of_le (by decide : 0 < 2) (hm A hAL).1.1)
          exact fun h => Finset.disjoint_left.mp h (hAD ha) (hMS ha)
        · subst M
          obtain ⟨b, hb⟩ := card_pos.mp
            (lt_of_lt_of_le (by decide : 0 < 2) (hm B hBL).1.1)
          exact fun h => Finset.disjoint_left.mp h (hBD hb) (hMS hb)
      rcases hl D hDL S hS with h | h | h
      · exact (hSD h).elim
      · have hSG : S ∈ G := mem_filter.mpr
          ⟨Multiset.mem_toFinset.mpr hS, hAD.trans h, hBD.trans h⟩
        have heq : D = S := eq_of_subset_of_card_le h (hmax S hSG)
        subst S
        exact Or.inr disjoint_compl_left
      · exact Or.inr (disjoint_compl_left.mono_right h)
    refine ⟨A, B, Dᶜ, ?_⟩
    apply finish_terminal_splits L A B D A B Dᶜ hAL hBL hDL hAB hDA.symm hDB.symm
    · exact (hm A hAL).1
    · exact (hm B hBL).1
    · refine ⟨(hm D hDL).1.2, ?_⟩
      simpa using (hm D hDL).1.1
    · exact hdAB
    · exact Finset.disjoint_left.mpr fun x hx hxc => Finset.mem_compl.mp hxc (hAD hx)
    · exact Finset.disjoint_left.mpr fun x hx hxc => Finset.mem_compl.mp hxc (hBD hx)
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
    · exact fun a b => (across_compl D a b).symm
    · exact fun S hS => (hm S hS).1
    · exact hl
    · intro S hS
      exact ⟨minimal_terminal L hl hAF S hS,
        minimal_terminal L hl hBF S hS, hDterminal S hS⟩
  push_neg at hG
  obtain ⟨a, ha⟩ := card_pos.mp
    (lt_of_lt_of_le (by decide : 0 < 2) (hm A hAL).1.1)
  obtain ⟨b, hb⟩ := card_pos.mp
    (lt_of_lt_of_le (by decide : 0 < 2) (hm B hBL).1.1)
  have hspan : ∀ S ∈ L, across S a b = 1 := by
    intro S hS
    obtain ⟨M, hMF, hMS⟩ := contains_minimal L S hS
    have hM : M = A ∨ M = B := by
      have hMF' := hMF
      change M ∈ F at hMF'
      rw [hFAB] at hMF'
      simpa using hMF'
    rcases hM with hMA | hMB
    · subst M
      have hbS : b ∉ S := by
        intro hbS
        have hBS : B ⊆ S := (minimal_terminal L hl hBF S hS).resolve_right
          (fun h => Finset.disjoint_left.mp h hb hbS)
        exact hG ⟨S, mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hS, hMS, hBS⟩⟩
      simp [across, hMS ha, hbS]
    · subst M
      have haS : a ∉ S := by
        intro haS
        have hAS : A ⊆ S := (minimal_terminal L hl hAF S hS).resolve_right
          (fun h => Finset.disjoint_left.mp h ha haS)
        exact hG ⟨S, mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hS, hAS, hMS⟩⟩
      simp [across, haS, hMS hb]
  exact False.elim ((Nat.ne_of_lt (hd a b))
    (length_eq_card_of_all_across L a b hspan))

#print axioms terminal_splits
end
end HalfCuts
