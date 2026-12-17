import TerminalChains

/-!
# Component updates for terminal chains

One selected edge merges two components. All other components stay unchanged.
-/

namespace TerminalChains

open Finset OddConditioning

variable {V : Type} [Fintype V] [DecidableEq V]
variable {τ : V → V} {S T : Finset (V × V)} {u v x : V}

omit [Fintype V] [DecidableEq V] in
theorem linked_tau (τ : V → V) (S : Finset (V × V)) (u : V) :
    Linked τ S u (τ u) := by
  intro f hf
  exact hf.1 u

omit [Fintype V] [DecidableEq V] in
theorem linked_edge {e : V × V} (he : e ∈ S) : Linked τ S e.1 e.2 := by
  intro f hf
  exact hf.2 e he

omit [Fintype V] [DecidableEq V] in
theorem linked_mono (hST : S ⊆ T) (hxy : Linked τ S u v) : Linked τ T u v := by
  intro f hf
  exact hxy f ⟨hf.1, fun e he => hf.2 e (hST he)⟩

omit [DecidableEq V] in
theorem part_mono (hST : S ⊆ T) : part τ S u ⊆ part τ T u := by
  intro y hy
  exact mem_part.mpr (linked_mono hST (mem_part.mp hy))

private theorem respects_component (τ : V → V) (S : Finset (V × V)) (u : V) :
    Respects τ S (fun z => decide (z ∈ part τ S u)) := by
  have E := linked_equiv τ S
  constructor
  · intro z
    simp only [decide_eq_decide, mem_part]
    exact ⟨fun h => E.trans h (linked_tau τ S z),
      fun h => E.trans h (E.symm (linked_tau τ S z))⟩
  · intro e he
    simp only [decide_eq_decide, mem_part]
    exact ⟨fun h => E.trans h (linked_edge he),
      fun h => E.trans h (E.symm (linked_edge he))⟩

private theorem respects_two_components (τ : V → V) (S : Finset (V × V)) (u v : V) :
    Respects τ S (fun z => decide (z ∈ part τ S u ∪ part τ S v)) := by
  have hu := respects_component τ S u
  have hv := respects_component τ S v
  constructor
  · intro z
    simp only [mem_union, decide_eq_decide]
    rw [show z ∈ part τ S u ↔ τ z ∈ part τ S u by
      simpa only [decide_eq_decide] using hu.1 z]
    rw [show z ∈ part τ S v ↔ τ z ∈ part τ S v by
      simpa only [decide_eq_decide] using hv.1 z]
  · intro e he
    simp only [mem_union, decide_eq_decide]
    rw [show e.1 ∈ part τ S u ↔ e.2 ∈ part τ S u by
      simpa only [decide_eq_decide] using hu.2 e he]
    rw [show e.1 ∈ part τ S v ↔ e.2 ∈ part τ S v by
      simpa only [decide_eq_decide] using hv.2 e he]

/-- A new edge merges the components of its endpoints. -/
theorem part_insert (τ : V → V) (S : Finset (V × V)) (u v : V) :
    part τ (insert (u, v) S) u = part τ S u ∪ part τ S v := by
  ext y
  constructor
  · intro hy
    have hnew := mem_part.mp hy
    let f : V → Bool := fun z => decide (z ∈ part τ S u ∪ part τ S v)
    have hf : Respects τ (insert (u, v) S) f := by
      have hold : Respects τ S f := respects_two_components τ S u v
      refine ⟨hold.1, ?_⟩
      intro e he
      rcases mem_insert.mp he with rfl | he
      · have huMem : u ∈ part τ S u ∪ part τ S v :=
          mem_union_left _ (self_mem τ S u)
        have hvMem : v ∈ part τ S u ∪ part τ S v :=
          mem_union_right _ (self_mem τ S v)
        simp [f, huMem, hvMem]
      · exact hold.2 e he
    have huy := hnew f hf
    have huMem : u ∈ part τ S u ∪ part τ S v :=
      mem_union_left _ (self_mem τ S u)
    have hu : f u = true := by simp [f, huMem]
    have : f y = true := huy.symm.trans hu
    simpa [f] using this
  · intro hy
    rcases mem_union.mp hy with hy | hy
    · exact part_mono (subset_insert (u, v) S) hy
    · apply mem_part.mpr
      have huv : Linked τ (insert (u, v) S) u v :=
        linked_edge (mem_insert_self (u, v) S)
      exact (linked_equiv τ _).trans huv
        (linked_mono (subset_insert (u, v) S) (mem_part.mp hy))

/-- Each vertex in a merged component has the merged component as its part. -/
theorem part_insert_of_mem (hy : x ∈ part τ S u ∪ part τ S v) :
    part τ (insert (u, v) S) x = part τ S u ∪ part τ S v := by
  have hux : Linked τ (insert (u, v) S) u x := by
    apply mem_part.mp
    rw [part_insert]
    exact hy
  rw [part_eq.mpr ((linked_equiv τ _).symm hux), part_insert]

/-- A component that does not contain an endpoint stays unchanged. -/
theorem part_insert_of_not_mem (hx : x ∉ part τ S u ∪ part τ S v) :
    part τ (insert (u, v) S) x = part τ S x := by
  apply Subset.antisymm
  · intro y hy
    let f : V → Bool := fun z => decide (z ∈ part τ S x)
    have hold : Respects τ S f := respects_component τ S x
    have huv : f u = f v := by
      have hu : u ∉ part τ S x := by
        intro hu
        apply hx
        exact mem_union_left _ (mem_part.mpr
          ((linked_equiv τ S).symm (mem_part.mp hu)))
      have hv : v ∉ part τ S x := by
        intro hv
        apply hx
        exact mem_union_right _ (mem_part.mpr
          ((linked_equiv τ S).symm (mem_part.mp hv)))
      simp [f, hu, hv]
    have hf : Respects τ (insert (u, v) S) f := by
      refine ⟨hold.1, ?_⟩
      intro e he
      rcases mem_insert.mp he with rfl | he
      · exact huv
      · exact hold.2 e he
    have hxy := mem_part.mp hy f hf
    have hxMem : x ∈ part τ S x := self_mem τ S x
    have hfx : f x = true := by simp [f, hxMem]
    have : f y = true := hxy.symm.trans hfx
    simpa [f] using this
  · exact part_mono (subset_insert (u, v) S)

/-- An insertion replaces its endpoint parts with their union. -/
theorem parts_insert (τ : V → V) (S : Finset (V × V)) (u v : V) :
    parts τ (insert (u, v) S) =
      insert (part τ S u ∪ part τ S v)
        (((parts τ S).erase (part τ S u)).erase (part τ S v)) := by
  ext B
  constructor
  · intro hB
    obtain ⟨x, _, rfl⟩ := mem_image.mp hB
    by_cases hx : x ∈ part τ S u ∪ part τ S v
    · simp [part_insert_of_mem hx]
    · have hnew := part_insert_of_not_mem hx
      rw [hnew]
      apply mem_insert_of_mem
      apply mem_erase.mpr
      refine ⟨?_, mem_erase.mpr ⟨?_, part_mem τ S x⟩⟩
      · intro heq
        apply hx
        exact mem_union_right _ (heq ▸ self_mem τ S x)
      · intro heq
        apply hx
        exact mem_union_left _ (heq ▸ self_mem τ S x)
  · intro hB
    rcases mem_insert.mp hB with rfl | hB
    · rw [← part_insert]
      exact part_mem τ (insert (u, v) S) u
    · obtain ⟨hneV, hB⟩ := mem_erase.mp hB
      obtain ⟨hneU, hB⟩ := mem_erase.mp hB
      obtain ⟨x, _, rfl⟩ := mem_image.mp hB
      have hx : x ∉ part τ S u ∪ part τ S v := by
        intro hx
        rcases mem_union.mp hx with hx | hx
        · exact hneU (part_eq.mpr ((linked_equiv τ S).symm (mem_part.mp hx)))
        · exact hneV (part_eq.mpr ((linked_equiv τ S).symm (mem_part.mp hx)))
      have hm := part_mem τ (insert (u, v) S) x
      rwa [part_insert_of_not_mem hx] at hm

omit [Fintype V] in
/-- An insertion into a matching uses a selected edge again or uses two endpoints that are not covered. -/
theorem matching_insert_old_or_free
    (hM : IsMatching (insert (u, v) S)) :
    (u, v) ∈ S ∨ (v, u) ∈ S ∨ (u ∉ covered S ∧ v ∉ covered S) := by
  by_cases hold : (u, v) ∈ S
  · exact .inl hold
  by_cases hrev : (v, u) ∈ S
  · exact .inr (.inl hrev)
  · right
    right
    have huv : u ≠ v := hM.1 (u, v) (mem_insert_self _ _)
    constructor
    · intro hu
      obtain ⟨w, hw | hw⟩ := mem_covered.mp hu
      · have hsame := hM.2 (u, v) (mem_insert_self _ _) (u, w)
          (mem_insert_of_mem hw) (Or.inl rfl)
        rcases hsame with h | h <;> simp only [Prod.mk.injEq] at h
        · exact hold (h.2 ▸ hw)
        · exact huv h.2.symm
      · have hsame := hM.2 (u, v) (mem_insert_self _ _) (w, u)
          (mem_insert_of_mem hw) (Or.inr (Or.inl rfl))
        rcases hsame with h | h <;> simp only [Prod.mk.injEq] at h
        · exact huv h.2.symm
        · exact hrev (h.2 ▸ hw)
    · intro hv
      obtain ⟨w, hw | hw⟩ := mem_covered.mp hv
      · have hsame := hM.2 (u, v) (mem_insert_self _ _) (v, w)
          (mem_insert_of_mem hw) (Or.inr (Or.inr (Or.inl rfl)))
        rcases hsame with h | h <;> simp only [Prod.mk.injEq] at h
        · exact huv h.1
        · exact hrev (h.1 ▸ hw)
      · have hsame := hM.2 (u, v) (mem_insert_self _ _) (w, v)
          (mem_insert_of_mem hw) (Or.inr (Or.inr (Or.inr rfl)))
        rcases hsame with h | h <;> simp only [Prod.mk.injEq] at h
        · exact hold (h.1 ▸ hw)
        · exact huv h.1

/-- A selected edge in the opposite direction does not change a component. -/
theorem part_insert_of_reverse (hrev : (v, u) ∈ S) :
    part τ (insert (u, v) S) x = part τ S x := by
  ext y
  simp only [mem_part]
  constructor
  · intro h f hf
    apply h f
    refine ⟨hf.1, ?_⟩
    intro e he
    rcases mem_insert.mp he with rfl | he
    · exact (hf.2 (v, u) hrev).symm
    · exact hf.2 e he
  · intro h f hf
    exact h f ⟨hf.1, fun e he => hf.2 e (mem_insert_of_mem he)⟩

omit [Fintype V] in
/-- A selected edge in the opposite direction does not change the covered vertices. -/
theorem covered_insert_of_reverse (hrev : (v, u) ∈ S) :
    covered (insert (u, v) S) = covered S := by
  apply Subset.antisymm
  · rw [covered_insert]
    intro x hx
    simp only [mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · exact mem_covered.mpr ⟨v, .inr hrev⟩
    · exact mem_covered.mpr ⟨u, .inl hrev⟩
    · exact hx
  · exact covered_subset (subset_insert (u, v) S)

/-- Removal of one selected edge keeps the set correct. -/
theorem Valid.erase {e : V × V} (hS : Valid τ S) (he : e ∈ S) :
    Valid τ (S.erase e) := by
  rcases e with ⟨u, v⟩
  let R := S.erase (u, v)
  have hSR : insert (u, v) R = S := by
    exact insert_erase he
  have hIns : Valid τ (insert (u, v) R) := hSR.symm ▸ hS
  have hR : IsMatching R := isMatching_subset (subset_insert (u, v) R) hIns.1
  refine ⟨hR, ?_⟩
  rcases matching_insert_old_or_free hIns.1 with hold | hrev | hfree
  · exact absurd hold (not_mem_erase _ _)
  · intro x
    have hx := hIns.2 x
    simpa only [free, part_insert_of_reverse hrev,
      covered_insert_of_reverse hrev] using hx
  · intro x
    rcases hfree with ⟨hu, hv⟩
    by_cases hx : x ∈ part τ R u ∪ part τ R v
    · rcases mem_union.mp hx with hxu | hxv
      · have hpart : part τ R x = part τ R u :=
          part_eq.mpr ((linked_equiv τ R).symm (mem_part.mp hxu))
        rw [hpart]
        exact ⟨u, mem_sdiff.mpr ⟨self_mem τ R u, hu⟩⟩
      · have hpart : part τ R x = part τ R v :=
          part_eq.mpr ((linked_equiv τ R).symm (mem_part.mp hxv))
        rw [hpart]
        exact ⟨v, mem_sdiff.mpr ⟨self_mem τ R v, hv⟩⟩
    · obtain ⟨y, hy⟩ := hIns.2 x
      change y ∈ part τ (insert (u, v) R) x \ covered (insert (u, v) R) at hy
      have ⟨hyPart, hyFree⟩ := mem_sdiff.mp hy
      refine ⟨y, mem_sdiff.mpr ⟨?_, ?_⟩⟩
      · rwa [part_insert_of_not_mem hx] at hyPart
      · exact fun hy => hyFree (covered_subset (subset_insert (u, v) R) hy)

/-- Each subset of a correct selected-edge set is correct. -/
theorem Valid.mono (hS : Valid τ S) (hTS : T ⊆ S) : Valid τ T := by
  classical
  refine Finset.strongInductionOn S
    (p := fun S => ∀ T, Valid τ S → T ⊆ S → Valid τ T) ?_ T hS hTS
  intro S ih T hValid hSub
  by_cases hEq : T = S
  · simpa [hEq] using hValid
  · have hne : (S \ T).Nonempty := by
      rw [sdiff_nonempty]
      exact fun h => hEq (Subset.antisymm hSub h)
    let e := hne.choose
    have ⟨heS, heT⟩ := mem_sdiff.mp hne.choose_spec
    change e ∈ S at heS
    change e ∉ T at heT
    have hTerase : T ⊆ S.erase e := by
      intro z hz
      exact mem_erase.mpr ⟨fun h => heT (h ▸ hz), hSub hz⟩
    exact ih (S.erase e) (erase_ssubset heS) T (Valid.erase hValid heS) hTerase

/-- An empty selected set has one involution orbit in each component. -/
theorem part_empty (hτ : Function.Involutive τ) (u : V) :
    part τ ∅ u = {u, τ u} := by
  ext x
  constructor
  · intro hx
    have hlink := mem_part.mp hx
    let f : V → Bool := fun z => decide (z = u ∨ z = τ u)
    have hf : Respects τ ∅ f := by
      constructor
      · intro z
        simp only [f, decide_eq_decide]
        constructor
        · rintro (rfl | hz)
          · exact .inr rfl
          · exact .inl (hτ u ▸ congrArg τ hz)
        · rintro (hz | hz)
          · exact .inr (hτ z ▸ congrArg τ hz)
          · exact .inl (hτ.injective hz)
      · simp
    have hux := hlink f hf
    have hu : f u = true := by simp [f]
    have : f x = true := hux.symm.trans hu
    simpa [f] using this
  · intro hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with hx | hx
    · subst x
      exact self_mem τ ∅ u
    · subst x
      exact mem_part.mpr (linked_tau τ ∅ u)

/-- The free and terminal counts of an empty component sum to two. -/
theorem empty_free_add_tips (hτ : Function.Involutive τ) (u : V) :
    (free ∅ (part τ ∅ u)).card + (tips τ (part τ ∅ u)).card = 2 := by
  rw [part_empty hτ]
  by_cases hfix : τ u = u
  · have hpair : ({u, τ u} : Finset V) = {u} := by ext; simp [hfix]
    rw [hpair]
    have htips : tips τ ({u} : Finset V) = {u} := by
      ext x
      simp only [tips, mem_filter, mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hfix⟩⟩
    rw [htips]
    simp [free, covered]
  · have htips : tips τ {u, τ u} = ∅ := by
      ext x
      simp only [tips, mem_filter, mem_insert, mem_singleton, not_mem_empty, iff_false]
      rintro ⟨rfl | rfl, hx⟩
      · exact hfix hx
      · exact hfix ((hτ u).symm.trans hx).symm
    rw [htips]
    simp [free, covered, card_pair (Ne.symm hfix)]

/-- The cardinal formula holds for an empty component. -/
theorem empty_card (hτ : Function.Involutive τ) (u : V) :
    (part τ ∅ u).card = 2 * len (part τ ∅ u) + (free ∅ (part τ ∅ u)).card := by
  rw [part_empty hτ]
  by_cases hfix : τ u = u
  · have hpair : ({u, τ u} : Finset V) = {u} := by ext; simp [hfix]
    rw [hpair]
    simp [free, covered, len]
  · have hcard : ({u, τ u} : Finset V).card = 2 := card_pair (Ne.symm hfix)
    simp only [free, covered, image_empty, union_empty, sdiff_empty, hcard, len]

/-- The free set does not include the two endpoints after two components merge. -/
theorem free_insert_union (hne : part τ S u ≠ part τ S v) :
    free (insert (u, v) S) (part τ S u ∪ part τ S v) =
      (free S (part τ S u)).erase u ∪ (free S (part τ S v)).erase v := by
  have hdis := disjoint_of_ne (τ := τ) (S := S) hne
  have huB : u ∉ part τ S v := fun h =>
    (disjoint_left.mp hdis) (self_mem τ S u) h
  have hvA : v ∉ part τ S u := fun h =>
    (disjoint_left.mp hdis) h (self_mem τ S v)
  ext z
  simp only [free, mem_sdiff, mem_union, covered_insert, mem_insert, mem_erase]
  constructor
  · rintro ⟨hzA | hzB, hz⟩
    · exact .inl ⟨fun h => hz (.inl h), hzA, fun h => hz (.inr (.inr h))⟩
    · exact .inr ⟨fun h => hz (.inr (.inl h)), hzB, fun h => hz (.inr (.inr h))⟩
  · rintro (⟨hzu, hzA, hzCov⟩ | ⟨hzv, hzB, hzCov⟩)
    · refine ⟨.inl hzA, ?_⟩
      simp only [not_or]
      refine ⟨hzu, ?_, hzCov⟩
      intro hzv
      subst z
      exact hvA hzA
    · refine ⟨.inr hzB, ?_⟩
      simp only [not_or]
      refine ⟨?_, hzv, hzCov⟩
      intro hzu
      subst z
      exact huB hzB

omit [Fintype V] in
/-- The terminal set of a union is the union of its terminal sets. -/
theorem tips_union (A B : Finset V) :
    tips τ (A ∪ B) = tips τ A ∪ tips τ B := by
  ext z
  simp only [tips, mem_filter, mem_union]
  tauto

/-- The merged free count is the sum of the initial counts minus two. -/
theorem free_insert_union_card (hu : u ∉ covered S) (hv : v ∉ covered S)
    (hne : part τ S u ≠ part τ S v) :
    (free (insert (u, v) S) (part τ S u ∪ part τ S v)).card =
      (free S (part τ S u)).card + (free S (part τ S v)).card - 2 := by
  rw [free_insert_union hne]
  have hdis := disjoint_of_ne (τ := τ) (S := S) hne
  have hfreeDis : Disjoint (free S (part τ S u)) (free S (part τ S v)) :=
    hdis.mono sdiff_subset sdiff_subset
  rw [card_union_of_disjoint (hfreeDis.mono (erase_subset _ _) (erase_subset _ _))]
  have hcu := card_erase_of_mem (mem_sdiff.mpr ⟨self_mem τ S u, hu⟩)
  have hcv := card_erase_of_mem (mem_sdiff.mpr ⟨self_mem τ S v, hv⟩)
  have hpu : 0 < (free S (part τ S u)).card :=
    card_pos.mpr ⟨u, mem_sdiff.mpr ⟨self_mem τ S u, hu⟩⟩
  have hpv : 0 < (free S (part τ S v)).card :=
    card_pos.mpr ⟨v, mem_sdiff.mpr ⟨self_mem τ S v, hv⟩⟩
  change #((free S (part τ S u)).erase u) = _ at hcu
  change #((free S (part τ S v)).erase v) = _ at hcv
  simp only [free] at hcu hcv hpu hpv ⊢
  omega

/-- Terminal counts add across different components. -/
theorem tips_union_card (hne : part τ S u ≠ part τ S v) :
    (tips τ (part τ S u ∪ part τ S v)).card =
      (tips τ (part τ S u)).card + (tips τ (part τ S v)).card := by
  rw [tips_union]
  have hdis := disjoint_of_ne (τ := τ) (S := S) hne
  apply card_union_of_disjoint
  apply hdis.mono
  · exact filter_subset _ _
  · exact filter_subset _ _

/-- Each correct component has two free endpoints or terminals in total. -/
theorem Valid.free_add_tips (hτ : Function.Involutive τ) (hS : Valid τ S)
    {B : Finset V} (hB : B ∈ parts τ S) :
    (free S B).card + (tips τ B).card = 2 := by
  induction S using Finset.induction_on generalizing B with
  | empty =>
      obtain ⟨x, _, rfl⟩ := mem_image.mp hB
      exact empty_free_add_tips hτ x
  | @insert e R he ih =>
      rcases e with ⟨u, v⟩
      have hR : Valid τ R := hS.mono (subset_insert (u, v) R)
      rcases matching_insert_old_or_free hS.1 with hold | hrev | hfree
      · exact absurd hold he
      · obtain ⟨x, _, rfl⟩ := mem_image.mp hB
        have hpart := part_insert_of_reverse (τ := τ) (x := x) hrev
        have hfreeEq : free (insert (u, v) R) (part τ (insert (u, v) R) x) =
            free R (part τ R x) := by
          simp only [free, hpart, covered_insert_of_reverse hrev]
        rw [hfreeEq, hpart]
        exact ih hR (part_mem τ R x)
      · rcases hfree with ⟨hu, hv⟩
        have huv : u ≠ v := hS.1.1 (u, v) (mem_insert_self _ _)
        have hcountU := ih hR (part_mem τ R u)
        have hcountV := ih hR (part_mem τ R v)
        have hne : part τ R u ≠ part τ R v := by
          intro heq
          have huFree : u ∈ free R (part τ R u) :=
            mem_sdiff.mpr ⟨self_mem τ R u, hu⟩
          have hvFree : v ∈ free R (part τ R u) := by
            apply mem_sdiff.mpr
            refine ⟨?_, hv⟩
            rw [heq]
            exact self_mem τ R v
          have hpairSub : ({u, v} : Finset V) ⊆ free R (part τ R u) := by
            intro z hz
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact huFree
            · exact hvFree
          have htwo : 2 ≤ (free R (part τ R u)).card := by
            have hp := card_le_card hpairSub
            rwa [card_pair huv] at hp
          have hcardFree : (free R (part τ R u)).card = 2 := by
            have : (tips τ (part τ R u)).card = 0 := by omega
            omega
          obtain ⟨y, hy⟩ := hS.2 u
          have hy' : y ∈ part τ R u \ covered (insert (u, v) R) := by
            change y ∈ part τ (insert (u, v) R) u \ covered (insert (u, v) R) at hy
            simpa [part_insert, heq] using hy
          have hyPart : y ∈ free R (part τ R u) :=
            mem_sdiff.mpr ⟨(mem_sdiff.mp hy').1,
              fun h => (mem_sdiff.mp hy').2 (by simp [covered_insert, h])⟩
          have hyu : y ≠ u := fun h => (mem_sdiff.mp hy').2 (by
            rw [covered_insert]
            simp [h])
          have hyv : y ≠ v := fun h => (mem_sdiff.mp hy').2 (by
            rw [covered_insert]
            simp [h])
          have hthree : 3 ≤ (free R (part τ R u)).card := by
            have hsub : ({y, u, v} : Finset V) ⊆ free R (part τ R u) := by
              exact insert_subset hyPart hpairSub
            have hc : ({y, u, v} : Finset V).card = 3 := by
              simp [hyu, hyv, huv]
            rw [← hc]
            exact card_le_card hsub
          omega
        obtain ⟨x, _, rfl⟩ := mem_image.mp hB
        by_cases hx : x ∈ part τ R u ∪ part τ R v
        · rw [part_insert_of_mem hx]
          rw [free_insert_union_card hu hv hne, tips_union_card hne]
          have hpu : 0 < (free R (part τ R u)).card :=
            card_pos.mpr ⟨u, mem_sdiff.mpr ⟨self_mem τ R u, hu⟩⟩
          have hpv : 0 < (free R (part τ R v)).card :=
            card_pos.mpr ⟨v, mem_sdiff.mpr ⟨self_mem τ R v, hv⟩⟩
          omega
        · have hpart := part_insert_of_not_mem hx
          have huX : u ∉ part τ R x := by
            intro h
            apply hx
            exact mem_union_left _ (mem_part.mpr
              ((linked_equiv τ R).symm (mem_part.mp h)))
          have hvX : v ∉ part τ R x := by
            intro h
            apply hx
            exact mem_union_right _ (mem_part.mpr
              ((linked_equiv τ R).symm (mem_part.mp h)))
          have hfreeEq : free (insert (u, v) R) (part τ (insert (u, v) R) x) =
              free R (part τ R x) := by
            rw [hpart]
            ext z
            simp only [free, mem_sdiff, covered_insert, mem_insert]
            constructor
            · rintro ⟨hzPart, hz⟩
              exact ⟨hzPart, fun h => hz (.inr (.inr h))⟩
            · rintro ⟨hzPart, hzCov⟩
              refine ⟨hzPart, ?_⟩
              simp only [not_or]
              refine ⟨?_, ?_, hzCov⟩
              · intro hzu
                subst z
                exact huX hzPart
              · intro hzv
                subst z
                exact hvX hzPart
          rw [hfreeEq, hpart]
          exact ih hR (part_mem τ R x)

/-- A correct new edge connects two different initial components. -/
theorem Valid.parts_ne_of_insert (hτ : Function.Involutive τ)
    (hS : Valid τ (insert (u, v) S)) (hu : u ∉ covered S) (hv : v ∉ covered S) :
    part τ S u ≠ part τ S v := by
  intro heq
  have hOld : Valid τ S := hS.mono (subset_insert (u, v) S)
  have huv : u ≠ v := hS.1.1 (u, v) (mem_insert_self _ _)
  have hcount := hOld.free_add_tips hτ (part_mem τ S u)
  have huFree : u ∈ free S (part τ S u) :=
    mem_sdiff.mpr ⟨self_mem τ S u, hu⟩
  have hvFree : v ∈ free S (part τ S u) := by
    apply mem_sdiff.mpr
    refine ⟨?_, hv⟩
    rw [heq]
    exact self_mem τ S v
  have hpairSub : ({u, v} : Finset V) ⊆ free S (part τ S u) := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact huFree
    · exact hvFree
  have htwo : 2 ≤ (free S (part τ S u)).card := by
    have hp := card_le_card hpairSub
    rwa [card_pair huv] at hp
  have hcardFree : (free S (part τ S u)).card = 2 := by omega
  obtain ⟨y, hy⟩ := hS.2 u
  change y ∈ part τ (insert (u, v) S) u \ covered (insert (u, v) S) at hy
  have hy' : y ∈ part τ S u \ covered (insert (u, v) S) := by
    simpa [part_insert, heq] using hy
  have hyPart : y ∈ free S (part τ S u) :=
    mem_sdiff.mpr ⟨(mem_sdiff.mp hy').1,
      fun h => (mem_sdiff.mp hy').2 (by rw [covered_insert]; simp [h])⟩
  have hyu : y ≠ u := fun h => (mem_sdiff.mp hy').2 (by
    rw [covered_insert]
    simp [h])
  have hyv : y ≠ v := fun h => (mem_sdiff.mp hy').2 (by
    rw [covered_insert]
    simp [h])
  have hsub : ({y, u, v} : Finset V) ⊆ free S (part τ S u) :=
    insert_subset hyPart hpairSub
  have hc : ({y, u, v} : Finset V).card = 3 := by simp [hyu, hyv, huv]
  have hthree := card_le_card hsub
  rw [hc, hcardFree] at hthree
  omega

/-- A correct component has two vertices for each internal selected edge. -/
theorem Valid.card_eq (hτ : Function.Involutive τ) (hS : Valid τ S)
    {B : Finset V} (hB : B ∈ parts τ S) :
    B.card = 2 * len B + (free S B).card := by
  induction S using Finset.induction_on generalizing B with
  | empty =>
      obtain ⟨x, _, rfl⟩ := mem_image.mp hB
      exact empty_card hτ x
  | @insert e R he ih =>
      rcases e with ⟨u, v⟩
      have hR : Valid τ R := hS.mono (subset_insert (u, v) R)
      rcases matching_insert_old_or_free hS.1 with hold | hrev | hfree
      · exact absurd hold he
      · obtain ⟨x, _, rfl⟩ := mem_image.mp hB
        have hpart := part_insert_of_reverse (τ := τ) (x := x) hrev
        have hfreeEq : free (insert (u, v) R) (part τ (insert (u, v) R) x) =
            free R (part τ R x) := by
          simp only [free, hpart, covered_insert_of_reverse hrev]
        rw [hfreeEq, hpart]
        exact ih hR (part_mem τ R x)
      · rcases hfree with ⟨hu, hv⟩
        have hne := hS.parts_ne_of_insert hτ hu hv
        have hcardU := ih hR (part_mem τ R u)
        have hcardV := ih hR (part_mem τ R v)
        have hcountU := hR.free_add_tips hτ (part_mem τ R u)
        have hcountV := hR.free_add_tips hτ (part_mem τ R v)
        obtain ⟨x, _, rfl⟩ := mem_image.mp hB
        by_cases hx : x ∈ part τ R u ∪ part τ R v
        · rw [part_insert_of_mem hx]
          have hdis := disjoint_of_ne (τ := τ) (S := R) hne
          have hcardUnion := card_union_of_disjoint hdis
          have hfreeCard := free_insert_union_card hu hv hne
          have hfreePos : 0 <
              (free (insert (u, v) R) (part τ R u ∪ part τ R v)).card := by
            obtain ⟨y, hy⟩ := hS.2 x
            rw [part_insert_of_mem hx] at hy
            exact card_pos.mpr ⟨y, hy⟩
          simp only [len]
          simp only [len] at hcardU hcardV
          omega
        · have hpart := part_insert_of_not_mem hx
          have huX : u ∉ part τ R x := by
            intro h
            apply hx
            exact mem_union_left _ (mem_part.mpr
              ((linked_equiv τ R).symm (mem_part.mp h)))
          have hvX : v ∉ part τ R x := by
            intro h
            apply hx
            exact mem_union_right _ (mem_part.mpr
              ((linked_equiv τ R).symm (mem_part.mp h)))
          have hfreeEq : free (insert (u, v) R) (part τ (insert (u, v) R) x) =
              free R (part τ R x) := by
            rw [hpart]
            ext z
            simp only [free, mem_sdiff, covered_insert, mem_insert]
            constructor
            · rintro ⟨hzPart, hz⟩
              exact ⟨hzPart, fun h => hz (.inr (.inr h))⟩
            · rintro ⟨hzPart, hzCov⟩
              refine ⟨hzPart, ?_⟩
              simp only [not_or]
              refine ⟨?_, ?_, hzCov⟩
              · intro hzu
                subst z
                exact huX hzPart
              · intro hzv
                subst z
                exact hvX hzPart
          rw [hfreeEq, hpart]
          exact ih hR (part_mem τ R x)

/-- A correct insertion connects different parts, and one of the parts has no terminal. -/
theorem valid_insert_iff (hτ : Function.Involutive τ) (hS : Valid τ S)
    (hu : u ∉ covered S) (hv : v ∉ covered S) :
    Valid τ (insert (u, v) S) ↔
      part τ S u ≠ part τ S v ∧
        (part τ S u ∈ pairs τ S ∨ part τ S v ∈ pairs τ S) := by
  constructor
  · intro hIns
    have hne := hIns.parts_ne_of_insert hτ hu hv
    refine ⟨hne, ?_⟩
    by_contra hpair
    push_neg at hpair
    have htU : tips τ (part τ S u) ≠ ∅ := by
      intro ht
      exact hpair.1 (by simp [pairs, part_mem, ht])
    have htV : tips τ (part τ S v) ≠ ∅ := by
      intro ht
      exact hpair.2 (by simp [pairs, part_mem, ht])
    have htUpos : 0 < (tips τ (part τ S u)).card := card_pos.mpr (nonempty_iff_ne_empty.mpr htU)
    have htVpos : 0 < (tips τ (part τ S v)).card := card_pos.mpr (nonempty_iff_ne_empty.mpr htV)
    have hcU := hS.free_add_tips hτ (part_mem τ S u)
    have hcV := hS.free_add_tips hτ (part_mem τ S v)
    have hfreeCard := free_insert_union_card hu hv hne
    have hpos : 0 < (free (insert (u, v) S)
        (part τ S u ∪ part τ S v)).card := by
      obtain ⟨x, hx⟩ := hIns.2 u
      rw [part_insert] at hx
      exact card_pos.mpr ⟨x, hx⟩
    omega
  · rintro ⟨hne, hpair⟩
    have huv : u ≠ v := fun h => hne (h ▸ rfl)
    have hMatch := isMatching_insert_free hS.1 huv hu hv
    refine ⟨hMatch, ?_⟩
    intro x
    by_cases hx : x ∈ part τ S u ∪ part τ S v
    · rw [part_insert_of_mem hx]
      apply card_pos.mp
      have hcU := hS.free_add_tips hτ (part_mem τ S u)
      have hcV := hS.free_add_tips hτ (part_mem τ S v)
      have hpU : 0 < (free S (part τ S u)).card :=
        card_pos.mpr (hS.2 u)
      have hpV : 0 < (free S (part τ S v)).card :=
        card_pos.mpr (hS.2 v)
      have hfreeCard := free_insert_union_card hu hv hne
      rcases hpair with hpair | hpair
      · have ht : (tips τ (part τ S u)).card = 0 := by
          simp [pairs] at hpair
          simp [hpair]
        omega
      · have ht : (tips τ (part τ S v)).card = 0 := by
          simp [pairs] at hpair
          simp [hpair]
        omega
    · have hpart := part_insert_of_not_mem hx
      obtain ⟨y, hy⟩ := hS.2 x
      refine ⟨y, ?_⟩
      change y ∈ part τ (insert (u, v) S) x \ covered (insert (u, v) S)
      have ⟨hyPart, hyCov⟩ := mem_sdiff.mp hy
      rw [hpart]
      apply mem_sdiff.mpr
      refine ⟨hyPart, ?_⟩
      rw [covered_insert]
      simp only [mem_insert, not_or]
      refine ⟨?_, ?_, hyCov⟩
      · intro hyu
        subst y
        apply hx
        exact mem_union_left _ (mem_part.mpr
          ((linked_equiv τ S).symm (mem_part.mp hyPart)))
      · intro hyv
        subst y
        apply hx
        exact mem_union_right _ (mem_part.mpr
          ((linked_equiv τ S).symm (mem_part.mp hyPart)))

/-- A correct insertion removes two initial paired parts and can put their union in the result. -/
theorem pairs_insert (hτ : Function.Involutive τ)
    (hIns : Valid τ (insert (u, v) S)) (hu : u ∉ covered S) (hv : v ∉ covered S) :
    pairs τ (insert (u, v) S) =
      if part τ S u ∈ pairs τ S ∧ part τ S v ∈ pairs τ S then
        insert (part τ S u ∪ part τ S v)
          (((pairs τ S).erase (part τ S u)).erase (part τ S v))
      else
        ((pairs τ S).erase (part τ S u)).erase (part τ S v) := by
  have hne := hIns.parts_ne_of_insert hτ hu hv
  ext C
  simp only [pairs, parts_insert, mem_filter, mem_insert, mem_erase]
  by_cases hC : C = part τ S u ∪ part τ S v
  · subst C
    rw [tips_union]
    have hUnionU : part τ S u ∪ part τ S v ≠ part τ S u := by
      intro h
      apply hne
      apply part_eq.mpr
      apply mem_part.mp
      rw [← h]
      exact mem_union_right _ (self_mem τ S v)
    have hUnionV : part τ S u ∪ part τ S v ≠ part τ S v := by
      intro h
      apply hne
      apply part_eq.mpr
      apply (linked_equiv τ S).symm
      apply mem_part.mp
      rw [← h]
      exact mem_union_left _ (self_mem τ S u)
    by_cases hU : tips τ (part τ S u) = ∅ <;>
      by_cases hV : tips τ (part τ S v) = ∅ <;>
      simp [tips_union, hU, hV, part_mem, hUnionU, hUnionV]
  · by_cases hU : tips τ (part τ S u) = ∅ <;>
      by_cases hV : tips τ (part τ S v) = ∅ <;>
      simp [hC, hU, hV, part_mem] <;> aesop

#print axioms part_insert
#print axioms part_insert_of_mem
#print axioms part_insert_of_not_mem
#print axioms matching_insert_old_or_free
#print axioms Valid.mono
#print axioms parts_insert
#print axioms Valid.free_add_tips
#print axioms Valid.card_eq
#print axioms valid_insert_iff
#print axioms pairs_insert

end TerminalChains
