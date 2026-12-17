import PrismValid

namespace PrismForest
open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

def monoPart (S : Finset (V I × V I)) (c : Bool) (C : Finset (V I)) : Prop :=
  ∀ u ∈ ends S C, u.2 = c

def mixedPart (S : Finset (V I × V I)) (C : Finset (V I)) : Prop :=
  ¬ monoPart S false C ∧ ¬ monoPart S true C

noncomputable def monoCount (S : Finset (V I × V I)) (c : Bool) : ℕ := by
  classical
  exact ((parts S).filter (monoPart S c)).card

noncomputable def mixedCount (S : Finset (V I × V I)) : ℕ := by
  classical
  exact ((parts S).filter (mixedPart S)).card

omit [Fintype I] [DecidableEq I] in
private theorem free_empty (u : V I) : free ∅ u := by
  intro v h
  simp [picked] at h

private theorem not_monoPart_empty_part (u : V I) (c : Bool) :
    ¬ monoPart (∅ : Finset (V I × V I)) c (part ∅ u) := by
  intro h
  have hu : u ∈ ends ∅ (part ∅ u) := by
    classical
    unfold ends
    exact mem_filter.mpr ⟨mem_part.mpr (linked_refl ∅ u),free_empty u⟩
  let v : V I := (u.1,!u.2)
  have hv : v ∈ ends ∅ (part ∅ u) := by
    classical
    unfold ends
    refine mem_filter.mpr ⟨?_,free_empty v⟩
    rw [part_empty]
    exact mem_insert_of_mem (mem_singleton_self v)
  have h₁ := h u hu
  have h₂ := h v hv
  rcases u with ⟨i,b⟩
  cases b <;> cases c <;> simp [v] at h₁ h₂

theorem monoCount_empty (c : Bool) :
    monoCount (∅ : Finset (V I × V I)) c = 0 := by
  classical
  rw [monoCount,card_eq_zero]
  apply filter_eq_empty_iff.mpr
  intro C hC hmono
  obtain ⟨u,_,rfl⟩ := mem_image.mp hC
  exact not_monoPart_empty_part u c hmono

theorem parts_empty :
    parts (∅ : Finset (V I × V I)) =
      (univ : Finset I).image (fun i => ({(i,false),(i,true)} : Finset (V I))) := by
  classical
  ext C
  simp only [parts,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨⟨i,b⟩,rfl⟩
    refine ⟨i,?_⟩
    rw [part_empty]
    cases b
    · rfl
    · ext x
      simp [eq_comm,or_comm]
  · rintro ⟨i,rfl⟩
    refine ⟨(i,false),?_⟩
    simpa using (part_empty ((i,false) : V I))

theorem card_parts_empty : (parts (∅ : Finset (V I × V I))).card = Fintype.card I := by
  classical
  rw [parts_empty,card_image_iff.mpr,card_univ]
  intro i _ j _ h
  change ({(i,false),(i,true)} : Finset (V I)) = {(j,false),(j,true)} at h
  have hm : (i,false) ∈ ({(j,false),(j,true)} : Finset (V I)) := by
    have hi : (i,false) ∈ ({(i,false),(i,true)} : Finset (V I)) := by simp
    rw [h] at hi
    exact hi
  simpa using hm

theorem mixedCount_empty : mixedCount (∅ : Finset (V I × V I)) = Fintype.card I := by
  classical
  rw [mixedCount,filter_true_of_mem,card_parts_empty]
  intro C hC
  obtain ⟨u,_,rfl⟩ := mem_image.mp hC
  exact ⟨not_monoPart_empty_part u false,not_monoPart_empty_part u true⟩

omit [Fintype I] in
private theorem free_insert_fixed_iff {S : Finset (V I × V I)} {u v x : V I}
    (h : fixed S u v) : free (insert (u,v) S) x ↔ free S x := by
  constructor
  · intro hx y hy
    apply hx y
    rcases hy with hy|hy
    · exact Or.inl (mem_insert_of_mem hy)
    · exact Or.inr (mem_insert_of_mem hy)
  · intro hx y hy
    simp only [picked,mem_insert,Prod.mk.injEq] at hy
    rcases hy with (hxy|hxy)|(hyx|hyx)
    · have hxu : free S u := hxy.1 ▸ hx
      have huv : u.2 ≠ v.2 := h.elim (fun hv => hv.2) (fun hp => hxu v hp)
      exact hxy.1 ▸ hxy.2 ▸ huv
    · exact hx y (Or.inl hxy)
    · have hxv : free S v := hyx.2 ▸ hx
      have hvu : v.2 ≠ u.2 := h.elim (fun hv => hv.2.symm)
        (fun hp => hxv u (by rcases hp with hp|hp <;> tauto))
      exact hyx.2 ▸ hyx.1 ▸ hvu
    · exact hx y (Or.inr hyx)

omit [Fintype I] in
theorem endsAny_insert_fixed {S : Finset (V I × V I)} {u v : V I} (h : fixed S u v)
    (C : Finset (V I)) : ends (insert (u,v) S) C = ends S C := by
  classical
  ext x
  simp [ends,free_insert_fixed_iff h]

theorem parts_insert_fixed {S : Finset (V I × V I)} {u v : V I} (h : fixed S u v) :
    parts (insert (u,v) S) = parts S := by
  classical
  rw [parts_insert,fixed_part_eq h]
  simp [mem_parts]

omit [Fintype I] in
theorem monoPart_insert_fixed {S : Finset (V I × V I)} {u v : V I} (h : fixed S u v)
    (c : Bool) (C : Finset (V I)) :
    monoPart (insert (u,v) S) c C ↔ monoPart S c C := by
  unfold monoPart
  rw [endsAny_insert_fixed h]

omit [Fintype I] in
theorem mixedPart_insert_fixed {S : Finset (V I × V I)} {u v : V I} (h : fixed S u v)
    (C : Finset (V I)) :
    mixedPart (insert (u,v) S) C ↔ mixedPart S C := by
  unfold mixedPart
  rw [monoPart_insert_fixed h,monoPart_insert_fixed h]

theorem monoCount_insert_fixed {S : Finset (V I × V I)} {u v : V I} (h : fixed S u v)
    (c : Bool) : monoCount (insert (u,v) S) c = monoCount S c := by
  classical
  unfold monoCount
  apply congrArg card
  ext C
  simp only [mem_filter,parts_insert_fixed h,monoPart_insert_fixed h]

theorem mixedCount_insert_fixed {S : Finset (V I × V I)} {u v : V I} (h : fixed S u v) :
    mixedCount (insert (u,v) S) = mixedCount S := by
  classical
  unfold mixedCount
  apply congrArg card
  ext C
  simp only [mem_filter,parts_insert_fixed h,mixedPart_insert_fixed h]

omit [DecidableEq I] in
private theorem endpoint_mem_ends {S : Finset (V I × V I)} {u : V I} (h : free S u) :
    u ∈ ends S (part S u) :=
  mem_ends.mpr ⟨mem_part.mpr (linked_refl S u),h⟩

omit [DecidableEq I] in
private theorem endpoint_mono_or_mixed {S : Finset (V I × V I)} {u : V I} (hu : free S u) :
    monoPart S u.2 (part S u) ∨ mixedPart S (part S u) := by
  by_cases hm : monoPart S u.2 (part S u)
  · exact Or.inl hm
  · right
    have huE := endpoint_mem_ends hu
    cases hc : u.2
    · refine ⟨by simpa [hc] using hm,?_⟩
      intro h
      have := h u huE
      simp [hc] at this
    · refine ⟨?_,by simpa [hc] using hm⟩
      intro h
      have := h u huE
      simp [hc] at this

private theorem other_end_opposite {S : Finset (V I × V I)} (hS : Valid S)
    {u z : V I} (hu : free S u) (hm : mixedPart S (part S u))
    (hz : z ∈ ends S (part S u)) (hzu : z ≠ u) : z.2 = !u.2 := by
  have huE := endpoint_mem_ends hu
  have hsub : ({u,z} : Finset (V I)) ⊆ ends S (part S u) := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact huE
    · exact hz
  have heq : ({u,z} : Finset (V I)) = ends S (part S u) := by
    apply eq_of_subset_of_card_le hsub
    rw [hS.ends_card u]
    simp [Ne.symm hzu]
  have hne : z.2 ≠ u.2 := by
    intro hrow
    have hmono : monoPart S u.2 (part S u) := by
      intro x hx
      rw [← heq] at hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl
      · rfl
      · exact hrow
    cases hc : u.2
    · exact hm.1 (by simpa [hc] using hmono)
    · exact hm.2 (by simpa [hc] using hmono)
  cases hurow : u.2 <;> cases hzrow : z.2 <;> simp_all

private theorem merged_mono_opposite {S : Finset (V I × V I)} (hS : Valid S)
    {u v : V I} (hh : horizontal u v) (hu : free S u) (hv : free S v)
    (hn : ¬ linked S u v) (hmu : mixedPart S (part S u))
    (hmv : mixedPart S (part S v)) :
    monoPart (insert (u,v) S) (!u.2) (part (insert (u,v) S) u) := by
  intro z hz
  rw [ends_insert_of_endpoint hh hn] at hz
  rcases mem_union.mp hz with hzu|hzv
  · exact other_end_opposite hS hu hmu (mem_of_mem_erase hzu) (ne_of_mem_erase hzu)
  · have hzopp := other_end_opposite hS hv hmv
      (mem_of_mem_erase hzv) (ne_of_mem_erase hzv)
    exact hzopp.trans (congrArg (fun b : Bool => !b) hh.2).symm

private theorem union_not_mem_parts {S : Finset (V I × V I)} {u v : V I}
    (hn : ¬ linked S u v) : part S u ∪ part S v ∉ parts S := by
  intro h
  obtain ⟨x,_,hx⟩ := mem_image.mp h
  have hu : u ∈ part S x := by
    rw [hx]
    exact mem_union_left _ (mem_part.mpr (linked_refl S u))
  have hv : v ∈ part S x := by
    rw [hx]
    exact mem_union_right _ (mem_part.mpr (linked_refl S v))
  exact hn (linked_trans (linked_symm (mem_part.mp hu)) (mem_part.mp hv))

private theorem count_insert_balance {S : Finset (V I × V I)} {u v : V I}
    (hn : ¬ linked S u v) (Q Q' : Finset (V I) → Prop)
    [DecidablePred Q] [DecidablePred Q'] :
    (∀ x, ¬ linked S x u → ¬ linked S x v → (Q' (part S x) ↔ Q (part S x))) →
    (((parts (insert (u,v) S)).filter Q').card + (if Q (part S u) then 1 else 0) +
        (if Q (part S v) then 1 else 0) =
      ((parts S).filter Q).card + (if Q' (part S u ∪ part S v) then 1 else 0)) := by
  classical
  intro hother
  let A := part S u
  let B := part S v
  let U := A ∪ B
  let F := parts S
  let M := F.filter Q
  have hAB : A ≠ B := fun h => hn (part_eq_iff_linked.mp h)
  have hU : U ∉ F := union_not_mem_parts hn
  have hrest : (((F.erase A).erase B).filter Q') = (M.erase A).erase B := by
    ext C
    simp only [M,F,mem_filter,mem_erase]
    constructor
    · rintro ⟨⟨hCB,hCA,hCF⟩,hQ'⟩
      obtain ⟨x,_,hx⟩ := mem_image.mp hCF
      have hxu : ¬ linked S x u := fun h => hCA (hx ▸ part_eq_iff_linked.mpr h)
      have hxv : ¬ linked S x v := fun h => hCB (hx ▸ part_eq_iff_linked.mpr h)
      refine ⟨hCB,hCA,hCF,?_⟩
      rw [← hx]
      exact (hother x hxu hxv).mp (hx ▸ hQ')
    · rintro ⟨hCB,hCA,hCF,hQ⟩
      obtain ⟨x,_,hx⟩ := mem_image.mp hCF
      have hxu : ¬ linked S x u := fun h => hCA (hx ▸ part_eq_iff_linked.mpr h)
      have hxv : ¬ linked S x v := fun h => hCB (hx ▸ part_eq_iff_linked.mpr h)
      refine ⟨⟨hCB,hCA,hCF⟩,?_⟩
      rw [← hx]
      exact (hother x hxu hxv).mpr (hx ▸ hQ)
  have hUrest : U ∉ (M.erase A).erase B := by
    intro h
    exact hU (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase h))).1
  have hAmem : A ∈ M ↔ Q A := by
    change A ∈ F.filter Q ↔ Q A
    rw [mem_filter]
    exact and_iff_right (by dsimp only [A,F]; exact mem_parts S u)
  have hBmem : B ∈ M ↔ Q B := by
    change B ∈ F.filter Q ↔ Q B
    rw [mem_filter]
    exact and_iff_right (by dsimp only [B,F]; exact mem_parts S v)
  have hremove : ((M.erase A).erase B).card + (if Q A then 1 else 0) +
      (if Q B then 1 else 0) = M.card := by
    by_cases hQA : Q A
    · have hA := hAmem.mpr hQA
      by_cases hQB : Q B
      · have hB : B ∈ M.erase A := mem_erase.mpr ⟨Ne.symm hAB,hBmem.mpr hQB⟩
        simp only [if_pos hQA,if_pos hQB]
        calc
          ((M.erase A).erase B).card + 1 + 1 = (M.erase A).card + 1 := by
            rw [card_erase_add_one hB]
          _ = M.card := card_erase_add_one hA
      · have hB : B ∉ M.erase A := fun h => hQB (hBmem.mp (mem_of_mem_erase h))
        simp only [if_pos hQA,if_neg hQB,add_zero,erase_eq_self.mpr hB]
        exact card_erase_add_one hA
    · have hA : M.erase A = M := erase_eq_self.mpr (fun h => hQA (hAmem.mp h))
      by_cases hQB : Q B
      · have hB := hBmem.mpr hQB
        simp only [if_neg hQA,zero_add,if_pos hQB,hA]
        exact card_erase_add_one hB
      · have hB : M.erase B = M := erase_eq_self.mpr (fun h => hQB (hBmem.mp h))
        simp [hQA,hQB,hA,hB]
  rw [parts_insert]
  change (((insert U ((F.erase A).erase B)).filter Q').card +
      (if Q A then 1 else 0) + (if Q B then 1 else 0) =
    M.card + (if Q' U then 1 else 0))
  simp only [filter_insert,hrest]
  by_cases hQU : Q' U
  · simp only [hQU,if_true,card_insert_of_not_mem hUrest]
    omega
  · simp only [hQU,if_false]
    omega

private theorem mono_other_iff {S : Finset (V I × V I)} {u v x : V I}
    (hh : horizontal u v) (hxu : ¬ linked S x u) (hxv : ¬ linked S x v)
    (c : Bool) :
    monoPart (insert (u,v) S) c (part S x) ↔ monoPart S c (part S x) := by
  have he := ends_insert_of_other hh hxu hxv
  rw [part_insert_of_other hxu hxv] at he
  unfold monoPart
  rw [he]

private theorem mixed_other_iff {S : Finset (V I × V I)} {u v x : V I}
    (hh : horizontal u v) (hxu : ¬ linked S x u) (hxv : ¬ linked S x v) :
    mixedPart (insert (u,v) S) (part S x) ↔ mixedPart S (part S x) := by
  unfold mixedPart
  rw [mono_other_iff hh hxu hxv,mono_other_iff hh hxu hxv]

private theorem erased_ends_nonempty {S : Finset (V I × V I)} (hS : Valid S)
    {u : V I} (hu : free S u) : ((ends S (part S u)).erase u).Nonempty := by
  rw [← card_pos]
  rw [card_erase_of_mem (endpoint_mem_ends hu),hS.ends_card u]
  omega

private theorem merged_mono_same {S : Finset (V I × V I)}
    {u v : V I} (hh : horizontal u v) (hn : ¬ linked S u v)
    (hmu : monoPart S u.2 (part S u)) (hmv : monoPart S u.2 (part S v)) :
    monoPart (insert (u,v) S) u.2 (part (insert (u,v) S) u) := by
  intro z hz
  rw [ends_insert_of_endpoint hh hn] at hz
  rcases mem_union.mp hz with hz|hz
  · exact hmu z (mem_of_mem_erase hz)
  · exact hmv z (mem_of_mem_erase hz)

omit [Fintype I] [DecidableEq I] in
private theorem mixed_of_opposite_ends {S : Finset (V I × V I)}
    {C : Finset (V I)} {c : Bool} {a b : V I}
    (ha : a ∈ ends S C) (hb : b ∈ ends S C) (hca : a.2 = c) (hcb : b.2 = !c) :
    mixedPart S C := by
  unfold mixedPart
  cases hc : c
  · constructor
    · intro hm
      have := hm b hb
      simp [hc] at hcb this
      rw [this] at hcb
      contradiction
    · intro hm
      have := hm a ha
      simp [hc] at hca this
      rw [this] at hca
      contradiction
  · constructor
    · intro hm
      have := hm a ha
      simp [hc] at hca this
      rw [this] at hca
      contradiction
    · intro hm
      have := hm b hb
      simp [hc] at hcb this
      rw [this] at hcb
      contradiction

private theorem merged_mixed_left {S : Finset (V I × V I)} (hS : Valid S)
    {u v : V I} (hh : horizontal u v) (hu : free S u) (hv : free S v)
    (hn : ¬ linked S u v) (hmu : monoPart S u.2 (part S u))
    (hmv : mixedPart S (part S v)) :
    mixedPart (insert (u,v) S) (part (insert (u,v) S) u) := by
  obtain ⟨a,ha⟩ := erased_ends_nonempty hS hu
  obtain ⟨b,hb⟩ := erased_ends_nonempty hS hv
  have he := ends_insert_of_endpoint hh hn
  have ha' : a ∈ ends (insert (u,v) S) (part (insert (u,v) S) u) := by
    rw [he]
    exact mem_union_left _ ha
  have hb' : b ∈ ends (insert (u,v) S) (part (insert (u,v) S) u) := by
    rw [he]
    exact mem_union_right _ hb
  apply mixed_of_opposite_ends ha' hb' (hmu a (mem_of_mem_erase ha))
  have hbrow := other_end_opposite hS hv hmv (mem_of_mem_erase hb) (ne_of_mem_erase hb)
  exact hbrow.trans (congrArg (fun c : Bool => !c) hh.2).symm

private theorem merged_mixed_right {S : Finset (V I × V I)} (hS : Valid S)
    {u v : V I} (hh : horizontal u v) (hu : free S u) (hv : free S v)
    (hn : ¬ linked S u v) (hmu : mixedPart S (part S u))
    (hmv : monoPart S u.2 (part S v)) :
    mixedPart (insert (u,v) S) (part (insert (u,v) S) u) := by
  obtain ⟨a,ha⟩ := erased_ends_nonempty hS hv
  obtain ⟨b,hb⟩ := erased_ends_nonempty hS hu
  have he := ends_insert_of_endpoint hh hn
  have ha' : a ∈ ends (insert (u,v) S) (part (insert (u,v) S) u) := by
    rw [he]
    exact mem_union_right _ ha
  have hb' : b ∈ ends (insert (u,v) S) (part (insert (u,v) S) u) := by
    rw [he]
    exact mem_union_left _ hb
  apply mixed_of_opposite_ends ha' hb' (hmv a (mem_of_mem_erase ha))
  exact other_end_opposite hS hu hmu (mem_of_mem_erase hb) (ne_of_mem_erase hb)

omit [Fintype I] [DecidableEq I] in
private theorem mixed_not_mono {S : Finset (V I × V I)} {C : Finset (V I)}
    (hm : mixedPart S C) (c : Bool) : ¬ monoPart S c C := by
  cases c
  · exact hm.1
  · exact hm.2

omit [Fintype I] [DecidableEq I] in
private theorem mono_not_mixed {S : Finset (V I × V I)} {C : Finset (V I)}
    {c : Bool} (hm : monoPart S c C) : ¬ mixedPart S C := by
  cases c
  · exact fun h => h.1 hm
  · exact fun h => h.2 hm

omit [Fintype I] [DecidableEq I] in
private theorem mono_not_opposite {S : Finset (V I × V I)} {C : Finset (V I)}
    {c : Bool} (hne : (ends S C).Nonempty) (hm : monoPart S c C) :
    ¬ monoPart S (!c) C := by
  rintro hm'
  obtain ⟨x,hx⟩ := hne
  have hc := hm x hx
  have hc' := hm' x hx
  cases c <;> simp_all

theorem counts_insert_mixed {S : Finset (V I × V I)} (hS : Valid S)
    {u v : V I} (hh : horizontal u v) (hu : free S u) (hv : free S v)
    (hn : ¬ linked S u v) (hmu : mixedPart S (part S u))
    (hmv : mixedPart S (part S v)) :
    monoCount (insert (u,v) S) u.2 = monoCount S u.2 ∧
      monoCount (insert (u,v) S) (!u.2) = monoCount S (!u.2) + 1 ∧
      mixedCount S = mixedCount (insert (u,v) S) + 2 := by
  classical
  let T := insert (u,v) S
  let U := part S u ∪ part S v
  have hpart : part T u = U := part_insert_of_endpoint
    (Or.inl (linked_refl S u))
  have hT : Valid T := valid_insert_iff.mpr
    ⟨hS,Or.inr ⟨hh,hu,hv,hn⟩⟩
  have hmopp : monoPart T (!u.2) U := by
    rw [← hpart]
    exact merged_mono_opposite hS hh hu hv hn hmu hmv
  have hnonempty : (ends T U).Nonempty := by
    rw [← card_pos,← hpart,hT.ends_card u]
    omega
  have hnmono : ¬ monoPart T u.2 U := by
    have := mono_not_opposite hnonempty hmopp
    simpa using this
  have hnmixed : ¬ mixedPart T U := mono_not_mixed hmopp
  have hc := count_insert_balance hn (monoPart S u.2) (monoPart T u.2)
    (fun x hxu hxv => mono_other_iff hh hxu hxv u.2)
  have hopp := count_insert_balance hn (monoPart S (!u.2)) (monoPart T (!u.2))
    (fun x hxu hxv => mono_other_iff hh hxu hxv (!u.2))
  have hmix := count_insert_balance hn (mixedPart S) (mixedPart T)
    (fun x hxu hxv => mixed_other_iff hh hxu hxv)
  change monoCount T u.2 + (if monoPart S u.2 (part S u) then 1 else 0) +
      (if monoPart S u.2 (part S v) then 1 else 0) = monoCount S u.2 +
      (if monoPart T u.2 U then 1 else 0) at hc
  change monoCount T (!u.2) + (if monoPart S (!u.2) (part S u) then 1 else 0) +
      (if monoPart S (!u.2) (part S v) then 1 else 0) = monoCount S (!u.2) +
      (if monoPart T (!u.2) U then 1 else 0) at hopp
  change mixedCount T + (if mixedPart S (part S u) then 1 else 0) +
      (if mixedPart S (part S v) then 1 else 0) = mixedCount S +
      (if mixedPart T U then 1 else 0) at hmix
  simp only [mixed_not_mono hmu,mixed_not_mono hmv,hnmono,hmopp,hmu,hmv,hnmixed,
    if_false,if_true,add_zero] at hc hopp hmix
  refine ⟨by simpa [T] using hc,by simpa [T] using hopp,?_⟩
  simpa [T,Nat.add_assoc] using hmix.symm

theorem counts_insert_not_mixed {S : Finset (V I × V I)} (hS : Valid S)
    {u v : V I} (hh : horizontal u v) (hu : free S u) (hv : free S v)
    (hn : ¬ linked S u v)
    (hnot : ¬ (mixedPart S (part S u) ∧ mixedPart S (part S v))) :
    monoCount S u.2 = monoCount (insert (u,v) S) u.2 + 1 ∧
      monoCount (insert (u,v) S) (!u.2) = monoCount S (!u.2) ∧
      mixedCount (insert (u,v) S) = mixedCount S := by
  classical
  let T := insert (u,v) S
  let U := part S u ∪ part S v
  have hpart : part T u = U := part_insert_of_endpoint
    (Or.inl (linked_refl S u))
  have hT : Valid T := valid_insert_iff.mpr
    ⟨hS,Or.inr ⟨hh,hu,hv,hn⟩⟩
  have hnonempty : (ends T U).Nonempty := by
    rw [← card_pos,← hpart,hT.ends_card u]
    omega
  have hc := count_insert_balance hn (monoPart S u.2) (monoPart T u.2)
    (fun x hxu hxv => mono_other_iff hh hxu hxv u.2)
  have hopp := count_insert_balance hn (monoPart S (!u.2)) (monoPart T (!u.2))
    (fun x hxu hxv => mono_other_iff hh hxu hxv (!u.2))
  have hmix := count_insert_balance hn (mixedPart S) (mixedPart T)
    (fun x hxu hxv => mixed_other_iff hh hxu hxv)
  change monoCount T u.2 + (if monoPart S u.2 (part S u) then 1 else 0) +
      (if monoPart S u.2 (part S v) then 1 else 0) = monoCount S u.2 +
      (if monoPart T u.2 U then 1 else 0) at hc
  change monoCount T (!u.2) + (if monoPart S (!u.2) (part S u) then 1 else 0) +
      (if monoPart S (!u.2) (part S v) then 1 else 0) = monoCount S (!u.2) +
      (if monoPart T (!u.2) U then 1 else 0) at hopp
  change mixedCount T + (if mixedPart S (part S u) then 1 else 0) +
      (if mixedPart S (part S v) then 1 else 0) = mixedCount S +
      (if mixedPart T U then 1 else 0) at hmix
  rcases endpoint_mono_or_mixed hu with hmu|hmu
  · rcases endpoint_mono_or_mixed hv with hmv|hmv
    · have hmv' : monoPart S u.2 (part S v) := by simpa [hh.2] using hmv
      have hmnew : monoPart T u.2 U := by
        rw [← hpart]
        exact merged_mono_same hh hn hmu hmv'
      have hnoppnew := mono_not_opposite hnonempty hmnew
      have hnmixnew := mono_not_mixed hmnew
      have hnoppu := mono_not_opposite ⟨u,endpoint_mem_ends hu⟩ hmu
      have hnoppv := mono_not_opposite ⟨v,endpoint_mem_ends hv⟩ hmv'
      have hnmixu := mono_not_mixed hmu
      have hnmixv := mono_not_mixed hmv'
      simp only [hmu,hmv',hmnew,hnoppu,hnoppv,hnoppnew,hnmixu,hnmixv,hnmixnew,
        if_true,if_false,add_zero] at hc hopp hmix
      refine ⟨by simpa [T] using hc.symm,by simpa [T] using hopp,by simpa [T] using hmix⟩
    · have hmnew : mixedPart T U := by
        rw [← hpart]
        exact merged_mixed_left hS hh hu hv hn hmu hmv
      have hncnew := mixed_not_mono hmnew u.2
      have hnoppnew := mixed_not_mono hmnew (!u.2)
      have hnoppu := mono_not_opposite ⟨u,endpoint_mem_ends hu⟩ hmu
      have hnmixu := mono_not_mixed hmu
      have hncv := mixed_not_mono hmv u.2
      have hnoppv := mixed_not_mono hmv (!u.2)
      simp only [hmu,hmv,hmnew,hncnew,hnoppnew,hnoppu,hnmixu,hncv,hnoppv,
        if_true,if_false,add_zero] at hc hopp hmix
      refine ⟨by simpa [T] using hc.symm,by simpa [T] using hopp,by simpa [T] using hmix⟩
  · rcases endpoint_mono_or_mixed hv with hmv|hmv
    · have hmv' : monoPart S u.2 (part S v) := by simpa [hh.2] using hmv
      have hmnew : mixedPart T U := by
        rw [← hpart]
        exact merged_mixed_right hS hh hu hv hn hmu hmv'
      have hncnew := mixed_not_mono hmnew u.2
      have hnoppnew := mixed_not_mono hmnew (!u.2)
      have hncu := mixed_not_mono hmu u.2
      have hnoppu := mixed_not_mono hmu (!u.2)
      have hnoppv := mono_not_opposite ⟨v,endpoint_mem_ends hv⟩ hmv'
      have hnmixv := mono_not_mixed hmv'
      simp only [hmu,hmv',hmnew,hncnew,hnoppnew,hncu,hnoppu,hnoppv,hnmixv,
        if_true,if_false,add_zero] at hc hopp hmix
      refine ⟨by simpa [T] using hc.symm,by simpa [T] using hopp,by simpa [T] using hmix⟩
    · exact False.elim (hnot ⟨hmu,hmv⟩)

theorem card_le_mixedCount_add {S : Finset (V I × V I)} (hS : Valid S) :
    Fintype.card I ≤ mixedCount S + 2 * S.card := by
  classical
  suffices h : ∀ T : Finset (V I × V I),
      Valid T → Fintype.card I ≤ mixedCount T + 2 * T.card by
    exact h S hS
  intro T
  induction T using Finset.induction_on with
  | empty =>
      intro _
      simp [mixedCount_empty]
  | @insert e T he ih =>
      intro hvalid
      rcases e with ⟨u,v⟩
      obtain ⟨hT,hstep⟩ := valid_insert_iff.mp hvalid
      have hold := ih hT
      rw [card_insert_of_not_mem he]
      rcases hstep with hfixed|⟨hh,hu,hv,hn⟩
      · rw [mixedCount_insert_fixed hfixed]
        omega
      · by_cases hm : mixedPart T (part T u) ∧ mixedPart T (part T v)
        · have hcounts := counts_insert_mixed hT hh hu hv hn hm.1 hm.2
          omega
        · have hcounts := counts_insert_not_mixed hT hh hu hv hn hm
          omega

#print axioms monoCount_empty
#print axioms parts_empty
#print axioms card_parts_empty
#print axioms mixedCount_empty
#print axioms endsAny_insert_fixed
#print axioms parts_insert_fixed
#print axioms monoCount_insert_fixed
#print axioms mixedCount_insert_fixed
#print axioms counts_insert_mixed
#print axioms counts_insert_not_mixed
#print axioms card_le_mixedCount_add

end PrismForest
