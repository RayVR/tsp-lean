import TenCutAssign

/-!
# Extend prescribed heads down a tree of ten-edge cuts

Maximal proper relevant shores and the residual singletons partition each
region. A simultaneous assignment at the parent gives admissible data
at each child, with no bound on the depth or the number of children.
-/

namespace RailBridge.Paired.Ten
open Finset
noncomputable section

open Uniform

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {z : V → Bool} {r : V} {C X A : Finset V} {F T : Finset E}

omit [DecidableEq E] in
private theorem comparable_child (hn : Nested g r) (ha : Child g z r A)
    (hx : Child g z r X) {v : V} (hv : v ∈ A) (hw : v ∈ X) : A ⊆ X ∨ X ⊆ A := by
  rcases ha with h|h
  · obtain ⟨u,rfl⟩ := card_eq_one.mp h
    exact .inl (singleton_subset_iff.mpr (mem_singleton.mp hv ▸ hw))
  rcases hx with h'|h'
  · obtain ⟨u,rfl⟩ := card_eq_one.mp h'
    exact .inr (singleton_subset_iff.mpr (mem_singleton.mp hw ▸ hv))
  rcases hn _ _ h.1 h'.1 h.2.1 h'.2.1 with h₁|h₁|h₁
  · exact .inl h₁
  · exact .inr h₁
  exact (disjoint_left.mp h₁ hv hw).elim

/-- Maximal proper members partition the region. Include singletons in the family. -/
theorem child_partition (R : Finset V → Prop) (hC : 1 < C.card)
    (hpos : ∀ X, R X → 0 < X.card)
    (hu : ∀ X Y, X ⊂ C → Y ⊂ C → R X → R Y → ¬ Disjoint X Y →
      (X ∪ Y) ⊂ C ∧ R (X ∪ Y)) :
    ∃ P : Finpartition C, (∀ X ∈ P.parts, X ⊂ C ∧ (X.card = 1 ∨ R X)) ∧
      (∀ A, A ⊂ C → R A → ∃ X ∈ P.parts, A ⊆ X) ∧
      ∀ X ∈ P.parts, ∀ A, A ⊂ C → R A → X ⊆ A → A ⊆ X := by
  classical
  let B := univ.filter fun X => X ⊂ C ∧ (X.card = 1 ∨ R X)
  let D := B.filter fun X => ∀ Y ∈ B, X ⊆ Y → Y ⊆ X
  have hd (X) (hx : X ∈ D) : X ⊂ C ∧ (X.card = 1 ∨ R X) :=
    (mem_filter.mp (mem_filter.mp hx).1).2
  have cover (A) (ha : A ⊂ C) (h : A.card = 1 ∨ R A) : ∃ X ∈ D, A ⊆ X := by
    have hm : A ∈ B := mem_filter.mpr ⟨mem_univ _,ha,h⟩
    obtain ⟨X,hx,hbig⟩ := exists_max_image (B.filter fun X => A ⊆ X) Finset.card
      ⟨A,mem_filter.mpr ⟨hm,Subset.rfl⟩⟩
    obtain ⟨hx,hax⟩ := mem_filter.mp hx
    refine ⟨X,mem_filter.mpr ⟨hx,?_⟩,hax⟩
    intro Y hy hxy
    have := hbig Y (mem_filter.mpr ⟨hy,hax.trans hxy⟩)
    rw [eq_of_subset_of_card_le hxy this]
  have hv (v) (h : v ∈ C) : ∃! X, X ∈ D ∧ v ∈ X := by
    have h₁ : {v} ⊂ C := ⟨singleton_subset_iff.mpr h,fun h' => by
      have := card_le_card h'
      rw [card_singleton] at this
      omega⟩
    obtain ⟨X,hx,hxv⟩ := cover {v} h₁ (.inl (card_singleton _))
    have h' := singleton_subset_iff.mp hxv
    refine ⟨X,⟨hx,h'⟩,?_⟩
    rintro Y ⟨hy,hyv⟩
    rcases (hd Y hy).2 with h|hh
    · obtain ⟨u,rfl⟩ := card_eq_one.mp h
      have hs := singleton_subset_iff.mpr (mem_singleton.mp hyv ▸ h' : u ∈ X)
      exact Subset.antisymm hs ((mem_filter.mp hy).2 X (mem_filter.mp hx).1 hs)
    rcases (hd X hx).2 with h|ht
    · obtain ⟨u,rfl⟩ := card_eq_one.mp h
      have hs := singleton_subset_iff.mpr (mem_singleton.mp h' ▸ hyv : u ∈ Y)
      exact Subset.antisymm ((mem_filter.mp hx).2 Y (mem_filter.mp hy).1 hs) hs
    obtain ⟨hs,hr⟩ := hu X Y (hd X hx).1 (hd Y hy).1 ht hh
      (fun h => disjoint_left.mp h h' hyv)
    have hj : X ∪ Y ∈ B := mem_filter.mpr ⟨mem_univ _,hs,.inr hr⟩
    exact Subset.antisymm (subset_union_right.trans ((mem_filter.mp hx).2 _ hj subset_union_left))
      (subset_union_left.trans ((mem_filter.mp hy).2 _ hj subset_union_right))
  have hne : ∅ ∉ D := by
    intro h
    rcases (hd _ h).2 with h|h
    · simp at h
    have := hpos _ h
    simp at this
  exact ⟨Finpartition.ofExistsUnique D (fun X hx => (hd X hx).1.1) hv hne,
    hd,fun A ha h => cover A ha (.inr h),fun X hx A ha h =>
      (mem_filter.mp hx).2 A (mem_filter.mpr ⟨mem_univ _,ha,.inr h⟩)⟩

omit [DecidableEq E] in
private theorem children (hn : Nested g r) (z : V → Bool) (hC : 1 < C.card) :
    ∃ P : Finpartition C, (∀ X ∈ P.parts, X ⊂ C ∧ Child g z r X) ∧
      ∀ A, A ⊂ C → Relevant g z r A → ∃ X ∈ P.parts, A ⊆ X := by
  have hpos (X) (h : Relevant g z r X) : 0 < X.card :=
    (by decide : 0 < 8).trans_le h.1.1
  suffices hu : ∀ X Y, X ⊂ C → Y ⊂ C → Relevant g z r X → Relevant g z r Y →
      ¬ Disjoint X Y → (X ∪ Y) ⊂ C ∧ Relevant g z r (X ∪ Y) by
    obtain ⟨P,hp,ha,_⟩ := child_partition _ hC hpos hu
    exact ⟨P,hp,ha⟩
  intro X Y hx hy ha hb hd
  obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp hd
  rcases comparable_child hn (.inr ha) (.inr hb) hv hv' with h|h
  · rw [union_eq_right.mpr h]
    exact ⟨hy,hb⟩
  rw [union_eq_left.mpr h]
  exact ⟨hx,ha⟩

variable [Nontrivial V]

/-- Each edge has one head, and each vertex has two heads.
The five heads prescribed at the parent keep their original positions. -/
theorem nested_heads (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hw : CutBound g) (hn : Nested g r) (hc : Allowed g z r C T) :
    ∃ H : V → Finset E, C.biUnion H = inside g C ∪ T ∧
      (∀ v ∈ C, H v ⊆ star g v ∧ (H v).card = 2) ∧
      ∀ A, A ⊆ C → Relevant g z r A → Mixed g z A (A.biUnion H ∩ border g A) := by
  induction C using Finset.strongInductionOn generalizing T with
  | _ C ih =>
    have hC : 1 < C.card := by
      rcases hc with ⟨rfl,_⟩|h
      · simpa using Fintype.one_lt_card (α := V)
      exact (by decide : 1 < 8).trans_le h.1.1.1
    obtain ⟨P,hp,ha⟩ := children hn z hC
    obtain ⟨L,hL,hX⟩ := assign_heads hg hl hw hn hc P (fun X hx => (hp X hx).2)
    have lift (X) (hx : X ∈ P.parts) :
        ∃ H : V → Finset E, X.biUnion H = L X ∧
          (∀ v ∈ X, H v ⊆ star g v ∧ (H v).card = 2) ∧
          ∀ A, A ⊆ X → Relevant g z r A → Mixed g z A (A.biUnion H ∩ border g A) := by
      obtain ⟨hi,hs,hc',hm⟩ := hX X hx
      rcases (hp X hx).2 with h|h
      · obtain ⟨v,rfl⟩ := card_eq_one.mp h
        simp only [card_singleton,mul_one] at hc'
        simp only [contacts,singleton_biUnion] at hs
        refine ⟨fun _ => L {v},by simp,?_,?_⟩
        · intro u hu
          obtain rfl := mem_singleton.mp hu
          exact ⟨hs,hc'⟩
        intro A hs' h'
        have := card_le_card hs'
        rw [card_singleton] at this
        have := h'.1.1
        omega
      have he : inside g X ∪ L X ∩ border g X = L X := by
        rw [contacts_eq hl] at hs
        exact Subset.antisymm (union_subset hi inter_subset_left) fun e h' =>
          (mem_union.mp (hs h')).elim (mem_union_left _) (fun hh => mem_union_right _ (mem_inter.mpr ⟨h',hh⟩))
      have := ih X (hp X hx).1 (T := L X ∩ border g X) (.inr ⟨h,hm h⟩)
      rw [he] at this
      exact this
    choose! G hG hG' hG'' using lift
    let H (v) := G (P.part v) v
    have hres (X) (hx : X ∈ P.parts) (A) (hs : A ⊆ X) : A.biUnion H = A.biUnion (G X) := by
      apply biUnion_congr rfl
      intro v hv
      simp only [H,P.part_eq_of_mem hx (hs hv)]
    have htop : C.biUnion H = inside g C ∪ T := by
      calc
        C.biUnion H = (P.parts.biUnion id).biUnion H :=
          congrArg (fun s : Finset V => s.biUnion H) P.biUnion_parts.symm
        _ = P.parts.biUnion L := by
          rw [biUnion_biUnion]
          exact biUnion_congr rfl fun X hx => (hres X hx X Subset.rfl).trans (hG X hx)
        _ = _ := hL
    refine ⟨H,htop,fun v hv => hG' _ (P.part_mem.mpr hv) v (P.mem_part_self.mpr hv),?_⟩
    intro A hs h
    by_cases he : A = C
    · subst A
      rw [htop,union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp (border_disjoint g C),
        empty_union,inter_eq_left.mpr hc.subset]
      rcases hc with ⟨rfl,_⟩|h'
      · exact (h.2.1 (mem_univ r)).elim
      exact h'.2
    obtain ⟨X,hx,hAX⟩ := ha A ⟨hs,fun h' => he (Subset.antisymm hs h')⟩ h
    rw [hres X hx A hAX]
    exact hG'' X hx A hAX h

#print axioms nested_heads

end
end RailBridge.Paired.Ten
