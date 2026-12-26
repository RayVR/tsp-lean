import VisitPairs

/-!
# A split that preserves the cut inequalities

A core shore that has no arm of one color needs one extra
connection in that color. A suitable split of the arms pays
for the extra connections in every shore.
-/

namespace CutParityLaw.Six
open Finset RailBridge RailBridge.Uniform
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {a : Fin 4 → V} {x : V} {b : E → ℕ} {c : Fin 4 → ℕ}

omit [Fintype E] in
private theorem separate_pairs (T : Finset E) (C : Finset E → Prop)
    (hc : ∀ D, C D → D ⊆ T ∧ D.card = 2)
    (hd : ∀ D F, C D → C F → D ≠ F → Disjoint D F)
    {k l : ℕ} (hk : k ∈ Set.Icc 1 2) (hl : l ∈ Set.Icc 1 2) (h : T.card = k + l) :
    ∃ A B : Finset E, A ∪ B = T ∧ Disjoint A B ∧ A.card = k ∧ B.card = l ∧
      ∀ D, C D → ¬ D ⊆ A ∧ ¬ D ⊆ B := by
  rw [Set.mem_Icc] at hk hl
  by_cases he : ∃ D, C D
  · obtain ⟨D,hD⟩ := he
    obtain ⟨ht,hn⟩ := hc _ hD
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < D.card by omega)
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (D.erase u).card by rw [card_erase_of_mem hu]; omega)
    obtain ⟨hvu,hv'⟩ := mem_erase.mp hv
    obtain ⟨W,hw,hc'⟩ := exists_subset_card_eq
      (show k - 1 ≤ (T \ D).card by rw [card_sdiff ht]; omega)
    let A := insert u W
    have ha : A ⊆ T := insert_subset (ht hu) (hw.trans sdiff_subset)
    have hA : A.card = k := by
      rw [show A = insert u W from rfl,card_insert_of_not_mem
        (show u ∉ W from fun h => (mem_sdiff.mp (hw h)).2 hu)]
      omega
    have hB : (T \ A).card = l := by rw [card_sdiff ha]; omega
    have hu' : u ∈ A := mem_insert_self _ _
    have hv'' : v ∈ T \ A := mem_sdiff.mpr ⟨ht hv',fun h =>
      (mem_sdiff.mp (hw ((mem_insert.mp h).resolve_left hvu))).2 hv'⟩
    refine ⟨A,T \ A,union_sdiff_of_subset ha,disjoint_sdiff,hA,hB,fun F hF => ?_⟩
    have hf := (hc _ hF).2
    by_cases hne : D = F
    · subst F
      exact ⟨fun h => (mem_sdiff.mp hv'').2 (h hv'),fun h => (mem_sdiff.mp (h hu)).2 hu'⟩
    have hi := disjoint_left.mp (hd _ _ hD hF hne)
    exact ⟨fun h => hi hu ((eq_of_subset_of_card_le h (by omega)).symm ▸ hu'),
      fun h => hi hv' ((eq_of_subset_of_card_le h (by omega)).symm ▸ hv'')⟩
  obtain ⟨A,ha,hA⟩ := exists_subset_card_eq (show k ≤ T.card by omega)
  exact ⟨A,T \ A,union_sdiff_of_subset ha,disjoint_sdiff,hA,
    by rw [card_sdiff ha]; omega,fun D hD => (he ⟨D,hD⟩).elim⟩

/-- A row pays one unit of rank for a class that has no arm of that row. -/
def misses (A D : Finset E) : ℕ :=
  if Disjoint A D then 1 else 0

theorem split_arms (h : ∀ e ∈ border g {x}, b e = 1)
    (hx : loadCut g a b c {x} = 4) (hc : Away g a b c x)
    (hev : ∀ S, Even (loadCut g a b c S)) {k l : ℕ}
    (hk : k ∈ Set.Icc 1 2) (hl : l ∈ Set.Icc 1 2) (ht : (border g {x}).card = k + l) :
    ∃ A B : Finset E, A ∪ B = border g {x} ∧ Disjoint A B ∧ A.card = k ∧ B.card = l ∧
      ∀ S : Finset V, S.Nonempty → x ∉ S →
        2 + 2 * ((arms g x S).card + misses A (arms g x S) + misses B (arms g x S)) ≤
          loadCut g a b c S := by
  obtain ⟨A,B,hu,hd,ha,hb,hsep⟩ := separate_pairs (border g {x}) (BlockedPair g a b c x)
    (by
      rintro D ⟨hD,S,_,_,rfl⟩
      exact ⟨filter_subset _ _,hD⟩)
    (fun _ _ h₁ h₂ => h₁.disjoint h hx hc h₂) hk hl ht
  refine ⟨A,B,hu,hd,ha,hb,fun S hn hS => ?_⟩
  obtain ⟨v,hv⟩ := hn
  have hv' : v ≠ x := by rintro rfl; contradiction
  have h₁ := hc S ⟨v,hv,hv'⟩
  have h₂ := hc (insert x S) ⟨v,mem_insert_of_mem hv,hv'⟩
  have h₃ := loadCut_insert h a c hS
  have h₄ := hev S
  let D := arms g x S
  have hsub : D ⊆ A ∪ B := hu.symm ▸ (filter_subset _ _)
  have hsmall (C : Finset E) (hs : D ⊆ C) (hC : C.card ≤ 2)
      (hf : ∀ F, BlockedPair g a b c x F → ¬ F ⊆ C) :
      4 + 2 * D.card ≤ loadCut g a b c S := by
    have := card_le_card hs
    obtain ⟨m,hm⟩ := h₄
    by_contra! hu
    exact hf D ⟨by omega,S,hS,by omega,rfl⟩ hs
  change 2 + 2 * (D.card + misses A D + misses B D) ≤ _
  have h₅ : loadCut g a b c (insert x S) + 2 * D.card =
      loadCut g a b c S + loadCut g a b c {x} := h₃
  unfold misses
  split_ifs with hA hB hB
  · have he : D = ∅ := eq_empty_iff_forall_not_mem.mpr fun e he =>
      (mem_union.mp (hsub he)).elim (fun h => disjoint_left.mp hA h he)
        (fun h => disjoint_left.mp hB h he)
    simp [he,h₁]
  · have hs : D ⊆ B := fun e he =>
      (mem_union.mp (hsub he)).resolve_left (fun h => disjoint_left.mp hA h he)
    have := hsmall B hs (hb.trans_le hl.2) (fun _ h => (hsep _ h).2)
    omega
  · have hs : D ⊆ A := fun e he =>
      (mem_union.mp (hsub he)).resolve_right (fun h => disjoint_left.mp hB h he)
    have := hsmall A hs (ha.trans_le hk.2) (fun _ h => (hsep _ h).1)
    omega
  omega

#print axioms split_arms

end
end CutParityLaw.Six
