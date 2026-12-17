import PrismForest

namespace PrismForest

open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The ends are the free vertices in a component. -/
noncomputable def ends (S : Finset (V I × V I)) (C : Finset (V I)) : Finset (V I) :=
  by
    classical
    exact C.filter (free S)

/-- An applicable selection is an open union of paths. -/
structure Valid (S : Finset (V I × V I)) : Prop where
  allowed : ∀ u v, picked S u v → vertical u v ∨ horizontal u v
  unique : ∀ u v w, picked S u v → picked S u w →
    u.2 = v.2 → u.2 = w.2 → v = w
  openPath : ∀ x, ∃ z ∈ part S x, free S z

omit [Fintype I] [DecidableEq I] in
private theorem picked_mono {S T : Finset (V I × V I)} (hTS : T ⊆ S)
    {u v : V I} (h : picked T u v) : picked S u v := by
  rcases h with h|h
  · exact Or.inl (hTS h)
  · exact Or.inr (hTS h)

omit [Fintype I] [DecidableEq I] in
private theorem free_mono {S T : Finset (V I × V I)} (hTS : T ⊆ S)
    {u : V I} (h : free S u) : free T u :=
  fun v hv => h v (picked_mono hTS hv)

omit [Fintype I] [DecidableEq I] in
private theorem linked_mono {S T : Finset (V I × V I)} (hTS : T ⊆ S)
    {u v : V I} (h : linked T u v) : linked S u v := by
  intro f hf
  apply h f
  intro x y hxy
  apply hf x y
  rcases hxy with hxy|hxy
  · exact Or.inl hxy
  · exact Or.inr (picked_mono hTS hxy)

omit [DecidableEq I] in
theorem Valid.empty : Valid (∅ : Finset (V I × V I)) := by
  refine ⟨?_,?_,?_⟩
  · intro u v h
    simp [picked] at h
  · intro u v w huv
    simp [picked] at huv
  · intro x
    refine ⟨x,mem_part.mpr (linked_refl ∅ x),?_⟩
    intro v h
    simp [picked] at h

/-- A subset of an applicable selection is applicable. -/
theorem Valid.mono {S T : Finset (V I × V I)} (hS : Valid S) (hTS : T ⊆ S) :
    Valid T := by
  classical
  refine ⟨fun u v h => hS.allowed u v (picked_mono hTS h),
    fun u v w h₁ h₂ => hS.unique u v w (picked_mono hTS h₁) (picked_mono hTS h₂),?_⟩
  intro x
  by_cases hfree : ∃ z ∈ part T x, free T z
  · exact hfree
  exfalso
  have saturated : ∀ a ∈ part T x, ∃ b, picked T a b ∧ a.2 = b.2 := by
    intro a ha
    have hn : ¬ free T a := fun hf => hfree ⟨a,ha,hf⟩
    unfold free at hn
    push_neg at hn
    exact hn
  have closed : ∀ {a b}, a ∈ part T x → fixed S a b → b ∈ part T x := by
    intro a b ha hab
    have hlink (h : fixed T a b) : b ∈ part T x :=
      mem_part.mpr (linked_trans (mem_part.mp ha) (fixed_linked h))
    rcases hab with hv|hp
    · exact hlink (Or.inl hv)
    · rcases hS.allowed a b hp with hv|hh
      · exact hlink (Or.inl hv)
      · obtain ⟨w,haw,heq⟩ := saturated a ha
        have hawS := picked_mono hTS haw
        have hbw := hS.unique a b w hp hawS hh.2 heq
        rw [hbw]
        exact mem_part.mpr
          (linked_trans (mem_part.mp ha) (fixed_linked (Or.inr haw)))
  let f := fun a => decide (a ∈ part T x)
  have hf : ∀ a b, fixed S a b → f a = f b := by
    intro a b hab
    apply Bool.eq_iff_iff.mpr
    simp only [f,decide_eq_true_eq]
    constructor
    · exact fun ha => closed ha hab
    · intro hb
      apply closed hb
      rcases hab with hv|hp
      · exact Or.inl ⟨hv.1.symm,Ne.symm hv.2⟩
      · exact Or.inr (by rcases hp with hp|hp <;> tauto)
  obtain ⟨z,hzS,hzfree⟩ := hS.openPath x
  have hxz : linked S x z := mem_part.mp hzS
  have hx : f x = true := by simp [f,mem_part,linked_refl]
  have hz : f z = true := (hxz f hf).symm.trans hx
  have hzT : z ∈ part T x := by simpa [f] using hz
  exact hfree ⟨z,hzT,free_mono hTS hzfree⟩

omit [Fintype I] [DecidableEq I] in
theorem mem_ends {S : Finset (V I × V I)} {C : Finset (V I)} {z : V I} :
    z ∈ ends S C ↔ z ∈ C ∧ free S z := by
  classical
  simp [ends]

/-- A new horizontal edge removes one end from each source component. -/
theorem ends_insert_of_endpoint {S : Finset (V I × V I)} {u v : V I}
    (hh : horizontal u v) (hn : ¬ linked S u v) :
    ends (insert (u,v) S) (part (insert (u,v) S) u) =
      (ends S (part S u)).erase u ∪ (ends S (part S v)).erase v := by
  classical
  have huv : v ∉ part S u := by simpa [mem_part] using hn
  have hvu : u ∉ part S v := by simpa [mem_part] using (fun h => hn (linked_symm h))
  rw [part_insert_of_endpoint (Or.inl (linked_refl S u))]
  ext z
  simp only [mem_ends,mem_union,mem_erase,free_insert_horizontal hh]
  constructor
  · rintro ⟨hz|hz,hfree,hzu,hzv⟩
    · exact Or.inl ⟨hzu,hz,hfree⟩
    · exact Or.inr ⟨hzv,hz,hfree⟩
  · rintro (⟨hzu,hz,hfree⟩|⟨hzv,hz,hfree⟩)
    · exact ⟨Or.inl hz,hfree,hzu,fun h => huv (h ▸ hz)⟩
    · exact ⟨Or.inr hz,hfree,fun h => hvu (h ▸ hz),hzv⟩

/-- A component that does not contain an endpoint keeps its ends. -/
theorem ends_insert_of_other {S : Finset (V I × V I)} {u v x : V I}
    (hh : horizontal u v) (hu : ¬ linked S x u) (hv : ¬ linked S x v) :
    ends (insert (u,v) S) (part (insert (u,v) S) x) = ends S (part S x) := by
  classical
  rw [part_insert_of_other hu hv]
  ext z
  simp only [mem_ends,free_insert_horizontal hh]
  constructor
  · exact fun h => ⟨h.1,h.2.1⟩
  · rintro ⟨hz,hfree⟩
    have hxz := mem_part.mp hz
    exact ⟨hz,hfree,fun h => hu (h ▸ hxz),fun h => hv (h ▸ hxz)⟩

private theorem part_insert_of_fixed {S : Finset (V I × V I)} {u v x : V I}
    (hfix : fixed S u v) : part (insert (u,v) S) x = part S x := by
  have huv := fixed_linked hfix
  by_cases hxu : linked S x u
  · rw [part_insert_of_endpoint (Or.inl hxu),
      part_eq_iff_linked.mpr hxu,part_eq_iff_linked.mpr huv]
    exact union_self _
  · have hxv : ¬ linked S x v := fun h => hxu (linked_trans h (linked_symm huv))
    exact part_insert_of_other hxu hxv

omit [Fintype I] in
private theorem free_insert_of_fixed {S : Finset (V I × V I)} {u v x : V I}
    (hfix : fixed S u v) : free (insert (u,v) S) x ↔ free S x := by
  constructor
  · intro h y hy
    apply h y
    rcases hy with hy|hy
    · exact Or.inl (mem_insert_of_mem hy)
    · exact Or.inr (mem_insert_of_mem hy)
  · intro h y hy
    simp only [picked,mem_insert,Prod.mk.injEq] at hy
    rcases hy with (hnew|hy)|(hnew|hy)
    · rcases hnew with ⟨hx,hy⟩
      rcases hfix with hv|hp
      · simpa [hx,hy] using hv.2
      · apply h y
        simpa [hx,hy,picked] using hp
    · exact h y (Or.inl hy)
    · rcases hnew with ⟨hx,hy⟩
      rcases hfix with hv|hp
      · simpa [hx,hy] using hv.2.symm
      · apply h y
        have hp' : picked S v u := by
          rcases hp with hp|hp
          · exact Or.inr hp
          · exact Or.inl hp
        simpa [hx,hy] using hp'
    · exact h y (Or.inr hy)

/-- A fixed edge does not change component ends. -/
theorem ends_insert_of_fixed {S : Finset (V I × V I)} {u v x : V I}
    (hfix : fixed S u v) :
    ends (insert (u,v) S) (part (insert (u,v) S) x) = ends S (part S x) := by
  classical
  rw [part_insert_of_fixed hfix]
  ext z
  simp only [mem_ends,free_insert_of_fixed hfix]

/-- Each component of an applicable selection has two ends. -/
theorem Valid.ends_card {S : Finset (V I × V I)} (hS : Valid S) :
    ∀ x, (ends S (part S x)).card = 2 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      intro x
      have he : ends ∅ (part ∅ x) = {x,(x.1,!x.2)} := by
        rw [part_empty]
        ext z
        simp [mem_ends,free,picked]
      rw [he]
      rcases x with ⟨i,b⟩
      cases b <;> simp
  | @insert e S he ih =>
      rcases e with ⟨u,v⟩
      intro x
      have hsub : S ⊆ insert (u,v) S := subset_insert _ _
      have hT : Valid S := hS.mono hsub
      by_cases hfix : fixed S u v
      · rw [ends_insert_of_fixed hfix]
        exact ih hT x
      have hnew : picked (insert (u,v) S) u v := by simp [picked]
      have hh : horizontal u v :=
        (hS.allowed u v hnew).resolve_left (fun h => hfix (Or.inl h))
      have hu : free S u := by
        intro w huw heqw
        have heq := hS.unique u v w hnew (picked_mono hsub huw) hh.2 heqw
        subst w
        exact hfix (Or.inr huw)
      have hv : free S v := by
        intro w hvw heqw
        have hnew' : picked (insert (u,v) S) v u := by
          rcases hnew with hnew|hnew
          · exact Or.inr hnew
          · exact Or.inl hnew
        have heq := hS.unique v u w hnew' (picked_mono hsub hvw) hh.2.symm heqw
        subst w
        apply hfix
        right
        rcases hvw with hvw|hvw
        · exact Or.inr hvw
        · exact Or.inl hvw
      have hn : ¬ linked S u v := by
        intro hlink
        have hpart : part (insert (u,v) S) u = part S u := by
          rw [part_insert_of_endpoint (Or.inl (linked_refl S u)),
            part_eq_iff_linked.mpr hlink,union_self]
        obtain ⟨z,hz,hzfree⟩ := hS.openPath u
        rw [hpart] at hz
        obtain ⟨hzfreeT,hzu,hzv⟩ := (free_insert_horizontal hh).mp hzfree
        have hendsu : u ∈ ends S (part S u) :=
          mem_ends.mpr ⟨mem_part.mpr (linked_refl S u),hu⟩
        have hendsv : v ∈ ends S (part S u) :=
          mem_ends.mpr ⟨mem_part.mpr hlink,hv⟩
        have hendsz : z ∈ ends S (part S u) := mem_ends.mpr ⟨hz,hzfreeT⟩
        have hsubset : ({u,v,z} : Finset (V I)) ⊆ ends S (part S u) := by
          intro a ha
          simp only [mem_insert,mem_singleton] at ha
          rcases ha with rfl|rfl|rfl
          · exact hendsu
          · exact hendsv
          · exact hendsz
        have huv : u ≠ v := fun h => hh.1 (congrArg Prod.fst h)
        have hthree : ({u,v,z} : Finset (V I)).card = 3 := by
          simp [huv,hzu,hzv,Ne.symm hzu,Ne.symm hzv]
        have hle := card_le_card hsubset
        rw [hthree,ih hT u] at hle
        omega
      have joined_card :
          ((ends S (part S u)).erase u ∪ (ends S (part S v)).erase v).card = 2 := by
        have huE : u ∈ ends S (part S u) :=
          mem_ends.mpr ⟨mem_part.mpr (linked_refl S u),hu⟩
        have hvE : v ∈ ends S (part S v) :=
          mem_ends.mpr ⟨mem_part.mpr (linked_refl S v),hv⟩
        have hdisj : Disjoint ((ends S (part S u)).erase u)
            ((ends S (part S v)).erase v) := by
          apply Finset.disjoint_left.mpr
          intro z hzu hzv
          exact Finset.disjoint_left.mp (part_disjoint hn)
            (mem_ends.mp (mem_of_mem_erase hzu)).1
            (mem_ends.mp (mem_of_mem_erase hzv)).1
        rw [card_union_of_disjoint hdisj,card_erase_of_mem huE,
          card_erase_of_mem hvE,ih hT u,ih hT v]
      by_cases hxu : linked S x u
      · rw [part_eq_iff_linked.mpr (linked_mono hsub hxu),
          ends_insert_of_endpoint hh hn]
        exact joined_card
      · by_cases hxv : linked S x v
        · have hxv' := linked_mono hsub hxv
          have huv' : linked (insert (u,v) S) v u := by
            exact fixed_linked (Or.inr (by rcases hnew with hnew|hnew <;> tauto))
          rw [part_eq_iff_linked.mpr (linked_trans hxv' huv'),
            ends_insert_of_endpoint hh hn]
          exact joined_card
        · rw [ends_insert_of_other hh hxu hxv]
          exact ih hT x

private theorem insert_condition_of_valid {S : Finset (V I × V I)} {u v : V I}
    (hV : Valid (insert (u,v) S)) :
    fixed S u v ∨
      (horizontal u v ∧ free S u ∧ free S v ∧ ¬ linked S u v) := by
  classical
  by_cases hfix : fixed S u v
  · exact Or.inl hfix
  right
  have hsub : S ⊆ insert (u,v) S := subset_insert _ _
  have hS := hV.mono hsub
  have hnew : picked (insert (u,v) S) u v := by simp [picked]
  have hh : horizontal u v :=
    (hV.allowed u v hnew).resolve_left (fun h => hfix (Or.inl h))
  have hu : free S u := by
    intro w huw heqw
    have heq := hV.unique u v w hnew (picked_mono hsub huw) hh.2 heqw
    subst w
    exact hfix (Or.inr huw)
  have hv : free S v := by
    intro w hvw heqw
    have hnew' : picked (insert (u,v) S) v u := by
      rcases hnew with hnew|hnew
      · exact Or.inr hnew
      · exact Or.inl hnew
    have heq := hV.unique v u w hnew' (picked_mono hsub hvw) hh.2.symm heqw
    subst w
    apply hfix
    right
    rcases hvw with hvw|hvw
    · exact Or.inr hvw
    · exact Or.inl hvw
  refine ⟨hh,hu,hv,?_⟩
  intro hlink
  have hpart : part (insert (u,v) S) u = part S u := by
    rw [part_insert_of_endpoint (Or.inl (linked_refl S u)),
      part_eq_iff_linked.mpr hlink,union_self]
  obtain ⟨z,hz,hzfree⟩ := hV.openPath u
  rw [hpart] at hz
  obtain ⟨hzfreeS,hzu,hzv⟩ := (free_insert_horizontal hh).mp hzfree
  have hsubset : ({u,v,z} : Finset (V I)) ⊆ ends S (part S u) := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with ha|ha|ha
    · rw [ha]
      exact mem_ends.mpr ⟨mem_part.mpr (linked_refl S u),hu⟩
    · rw [ha]
      exact mem_ends.mpr ⟨mem_part.mpr hlink,hv⟩
    · rw [ha]
      exact mem_ends.mpr ⟨hz,hzfreeS⟩
  have huv : u ≠ v := fun h => hh.1 (congrArg Prod.fst h)
  have hthree : ({u,v,z} : Finset (V I)).card = 3 := by
    simp [huv,hzu,hzv,Ne.symm hzu,Ne.symm hzv]
  have hle := card_le_card hsubset
  rw [hthree,hS.ends_card u] at hle
  omega

private theorem valid_insert_of_fixed {S : Finset (V I × V I)} {u v : V I}
    (hS : Valid S) (hfix : fixed S u v) : Valid (insert (u,v) S) := by
  have hallow : vertical u v ∨ horizontal u v := by
    rcases hfix with hv|hp
    · exact Or.inl hv
    · exact hS.allowed u v hp
  have old_of_row : ∀ {a b : V I}, picked (insert (u,v) S) a b →
      a.2 = b.2 → picked S a b := by
    intro a b hp hr
    simp only [picked,mem_insert,Prod.mk.injEq] at hp
    rcases hp with (hn|hp)|(hn|hp)
    · rcases hn with ⟨ha,hb⟩
      rcases hfix with hv|hold
      · exact absurd (ha ▸ hb ▸ hr) hv.2
      · simpa [ha,hb] using hold
    · exact Or.inl hp
    · rcases hn with ⟨ha,hb⟩
      rcases hfix with hv|hold
      · exact absurd (ha ▸ hb ▸ hr) hv.2.symm
      · have hold' : picked S v u := by
          rcases hold with hold|hold
          · exact Or.inr hold
          · exact Or.inl hold
        simpa [ha,hb] using hold'
    · exact Or.inr hp
  refine ⟨?_,?_,?_⟩
  · intro a b hp
    simp only [picked,mem_insert,Prod.mk.injEq] at hp
    rcases hp with (hn|hp)|(hn|hp)
    · rcases hn with ⟨rfl,rfl⟩
      exact hallow
    · exact hS.allowed a b (Or.inl hp)
    · rcases hn with ⟨rfl,rfl⟩
      rcases hallow with hv|hh
      · exact Or.inl ⟨hv.1.symm,hv.2.symm⟩
      · exact Or.inr ⟨hh.1.symm,hh.2.symm⟩
    · exact hS.allowed a b (Or.inr hp)
  · intro a b c hab hac hrb hrc
    exact hS.unique a b c (old_of_row hab hrb) (old_of_row hac hrc) hrb hrc
  · intro x
    obtain ⟨z,hz,hfree⟩ := hS.openPath x
    refine ⟨z,?_,?_⟩
    · rw [part_insert_of_fixed hfix]
      exact hz
    · exact (free_insert_of_fixed hfix).mpr hfree

private theorem valid_insert_of_new {S : Finset (V I × V I)} {u v : V I}
    (hS : Valid S) (hh : horizontal u v) (hu : free S u) (hv : free S v)
    (hn : ¬ linked S u v) : Valid (insert (u,v) S) := by
  classical
  have cases_of_picked : ∀ {a b : V I}, picked (insert (u,v) S) a b →
      picked S a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
    intro a b hp
    simp only [picked,mem_insert,Prod.mk.injEq] at hp
    rcases hp with (hnew|hold)|(hnew|hold)
    · exact Or.inr (Or.inl hnew)
    · exact Or.inl (Or.inl hold)
    · exact Or.inr (Or.inr ⟨hnew.2,hnew.1⟩)
    · exact Or.inl (Or.inr hold)
  have hallowRev : horizontal v u := ⟨hh.1.symm,hh.2.symm⟩
  have joined_card :
      ((ends S (part S u)).erase u ∪ (ends S (part S v)).erase v).card = 2 := by
    have huE : u ∈ ends S (part S u) :=
      mem_ends.mpr ⟨mem_part.mpr (linked_refl S u),hu⟩
    have hvE : v ∈ ends S (part S v) :=
      mem_ends.mpr ⟨mem_part.mpr (linked_refl S v),hv⟩
    have hdisj : Disjoint ((ends S (part S u)).erase u)
        ((ends S (part S v)).erase v) := by
      apply Finset.disjoint_left.mpr
      intro z hzu hzv
      exact Finset.disjoint_left.mp (part_disjoint hn)
        (mem_ends.mp (mem_of_mem_erase hzu)).1
        (mem_ends.mp (mem_of_mem_erase hzv)).1
    rw [card_union_of_disjoint hdisj,card_erase_of_mem huE,
      card_erase_of_mem hvE,hS.ends_card u,hS.ends_card v]
  refine ⟨?_,?_,?_⟩
  · intro a b hp
    rcases cases_of_picked hp with hp|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hS.allowed a b hp
    · exact Or.inr hh
    · exact Or.inr hallowRev
  · intro a b c hab hac hrb hrc
    rcases cases_of_picked hab with hab|⟨ha,hb⟩|⟨ha,hb⟩
    · rcases cases_of_picked hac with hac|⟨ha',hc⟩|⟨ha',hc⟩
      · exact hS.unique a b c hab hac hrb hrc
      · exfalso
        exact (hu b (ha' ▸ hab)) (ha' ▸ hrb)
      · exfalso
        exact (hv b (ha' ▸ hab)) (ha' ▸ hrb)
    · rcases cases_of_picked hac with hac|⟨ha',hc⟩|⟨ha',hc⟩
      · exfalso
        exact (hu c (ha ▸ hac)) (ha ▸ hrc)
      · exact hb.trans hc.symm
      · exfalso
        exact hh.1 (congrArg Prod.fst (ha.symm.trans ha'))
    · rcases cases_of_picked hac with hac|⟨ha',hc⟩|⟨ha',hc⟩
      · exfalso
        exact (hv c (ha ▸ hac)) (ha ▸ hrc)
      · exfalso
        exact hh.1 (congrArg Prod.fst (ha'.symm.trans ha))
      · exact hb.trans hc.symm
  · intro x
    have hcard : (ends (insert (u,v) S) (part (insert (u,v) S) x)).card = 2 := by
      by_cases hxu : linked S x u
      · rw [part_eq_iff_linked.mpr (linked_mono (subset_insert (u,v) S) hxu),
          ends_insert_of_endpoint hh hn]
        exact joined_card
      · by_cases hxv : linked S x v
        · have hxv' := linked_mono (subset_insert (u,v) S) hxv
          have huv' : linked (insert (u,v) S) v u :=
            fixed_linked (Or.inr (by simp [picked]))
          rw [part_eq_iff_linked.mpr (linked_trans hxv' huv'),
            ends_insert_of_endpoint hh hn]
          exact joined_card
        · rw [ends_insert_of_other hh hxu hxv]
          exact hS.ends_card x
    have hne : (ends (insert (u,v) S) (part (insert (u,v) S) x)).Nonempty :=
      card_pos.mp (by omega)
    obtain ⟨z,hz⟩ := hne
    exact ⟨z,(mem_ends.mp hz).1,(mem_ends.mp hz).2⟩

/-- This equivalence gives the two applicable insertion conditions. -/
theorem valid_insert_iff {S : Finset (V I × V I)} {u v : V I} :
    Valid (insert (u,v) S) ↔
      Valid S ∧ (fixed S u v ∨
        (horizontal u v ∧ free S u ∧ free S v ∧ ¬ linked S u v)) := by
  constructor
  · intro hV
    exact ⟨hV.mono (subset_insert (u,v) S),insert_condition_of_valid hV⟩
  · rintro ⟨hS,hfix|⟨hh,hu,hv,hn⟩⟩
    · exact valid_insert_of_fixed hS hfix
    · exact valid_insert_of_new hS hh hu hv hn

#print axioms Valid.empty
#print axioms Valid.mono
#print axioms Valid.ends_card
#print axioms ends_insert_of_endpoint
#print axioms ends_insert_of_other
#print axioms ends_insert_of_fixed
#print axioms valid_insert_iff

end PrismForest
