import ShortStar

/-!
# Short orders in a directed graph

Strong connectivity on at most five vertices gives an order for a tour of the matched pairs. A longest path with three vertices
gives a star. A path with four vertices has at most one external vertex.
-/

namespace HalfCuts
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem extend_labels (l : List I) (hl : l.Nodup) (h : l.length < Fintype.card I) :
    ∃ x, (x :: l).Nodup := by
  have hlc := List.toFinset_card_of_nodup hl
  have hne : ¬ (univ : Finset I) ⊆ l.toFinset := by
    intro hs
    have := card_le_card hs
    rw [card_univ,hlc] at this
    omega
  obtain ⟨x,_,hx⟩ := not_subset.mp hne
  exact ⟨x, List.nodup_cons.mpr ⟨by simpa using hx,hl⟩⟩

private theorem four_vertex_path (R : I → I → Prop) (hn : Fintype.card I = 5)
    (hr : ∀ i, R i i)
    (hc : ∀ S : Finset I, S.Nonempty → S ≠ univ → ∃ i ∈ S, ∃ j ∉ S, R i j)
    (a b c d x : I) (hd : [a,b,c,d,x].Nodup) (hab : R a b) (hbc : R b c) (hcd : R c d)
    (hno : ¬ ∃ a b c d x, [a,b,c,d,x].Nodup ∧ R a b ∧ R b c ∧ R c d ∧ R d x) :
    (R b x ∧ R x b) ∨ (R c x ∧ R x c) ∨ (R b a ∧ R d b ∧ R c x) ∨
    (R d c ∧ R c a ∧ R x b) ∨ ((∃ y, R y a ∧ R y x) ∧ (∃ z, R d z ∧ R x z)) := by
  have hall : [a,b,c,d,x].toFinset = univ :=
    eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hd,hn]; rfl)
  have hmem (i : I) : i = a ∨ i = b ∨ i = c ∨ i = d ∨ i = x := by
    have ht : i ∈ [a,b,c,d,x].toFinset := by rw [hall]; exact mem_univ _
    simpa using ht
  have hstep (i : I) : (∃ j, j ≠ i ∧ R i j) ∧ (∃ j, j ≠ i ∧ R j i) := by
    have hprop : ({i} : Finset I) ≠ univ := by
      intro h
      have := congrArg card h
      simp [hn] at this
    obtain ⟨v,hv,j,hj,hij⟩ := hc {i} (singleton_nonempty i) hprop
    have hcomp : ({i}ᶜ : Finset I).Nonempty := by
      rw [← card_pos,card_compl,card_singleton,hn]
      decide
    obtain ⟨u,hu,w,hw,huw⟩ := hc {i}ᶜ hcomp (by simp)
    simp only [mem_compl,mem_singleton,not_not] at hv hj hu hw
    exact ⟨⟨j,hj,hv ▸ hij⟩,u,hu,hw ▸ huw⟩
  simp at hd
  have hxa : ¬ R x a := fun h => hno ⟨x,a,b,c,d,by clear * - hd; simp; tauto,h,hab,hbc,hcd⟩
  have hdx : ¬ R d x := fun h => hno ⟨a,b,c,d,x,by clear * - hd; simp; tauto,hab,hbc,hcd,h⟩
  have hxb : R x b ∨ R x c ∨ R x d := by
    obtain ⟨i,hi,h⟩ := (hstep x).1
    have := hmem i
    clear * - this h hi hxa
    rcases this with e|e|e|e|e <;> subst i <;> tauto
  have hax : R a x ∨ R b x ∨ R c x := by
    obtain ⟨i,hi,h⟩ := (hstep x).2
    have := hmem i
    clear * - this h hi hdx
    rcases this with e|e|e|e|e <;> subst i <;> tauto
  have hda : ¬ R d a := by
    intro h
    rcases hxb with h' | h' | h'
    · exact hno ⟨x,b,c,d,a,by clear * - hd; simp; tauto,h',hbc,hcd,h⟩
    · exact hno ⟨x,c,d,a,b,by clear * - hd; simp; tauto,h',hcd,h,hab⟩
    exact hno ⟨x,d,a,b,c,by clear * - hd; simp; tauto,h',h,hab,hbc⟩
  have ha : R b a ∨ R c a := by
    obtain ⟨i,hi,h⟩ := (hstep a).2
    have := hmem i
    clear * - this h hi hxa hda
    rcases this with e|e|e|e|e <;> subst i <;> tauto
  have hd' : R d b ∨ R d c := by
    obtain ⟨i,hi,h⟩ := (hstep d).1
    have := hmem i
    clear * - this h hi hda hdx
    rcases this with e|e|e|e|e <;> subst i <;> tauto
  have h₁ (h : R a x) (h' : R x b) := hno ⟨a,x,b,c,d,by clear * - hd; simp; tauto,h,h',hbc,hcd⟩
  have h₂ (h : R b x) (h' : R x c) := hno ⟨a,b,x,c,d,by clear * - hd; simp; tauto,hab,h,h',hcd⟩
  have h₃ (h : R c x) (h' : R x d) := hno ⟨a,b,c,x,d,by clear * - hd; simp; tauto,hab,hbc,h,h'⟩
  have h₄ (h : R a x) (h' : R x c) (h'' : R d b) :=
    hno ⟨a,x,c,d,b,by clear * - hd; simp; tauto,h,h',hcd,h''⟩
  have h₅ (h : R c a) (h' : R b x) (h'' : R x d) :=
    hno ⟨c,a,b,x,d,by clear * - hd; simp; tauto,h,hab,h',h''⟩
  have h₆ (h : R d c) (h' : R c x) (h'' : R x b) (h''' : R b a) :=
    hno ⟨d,c,x,b,a,by clear * - hd; simp; tauto,h,h',h'',h'''⟩
  have hp : (R a x ∨ (R b a ∧ R b x) ∨ (R c a ∧ R c x)) → ∃ y, R y a ∧ R y x := by
    rintro (h|h|h)
    · exact ⟨a,hr a,h⟩
    · exact ⟨b,h⟩
    exact ⟨c,h⟩
  have hq : (R x d ∨ (R d b ∧ R x b) ∨ (R d c ∧ R x c)) → ∃ z, R d z ∧ R x z := by
    rintro (h|h|h)
    · exact ⟨d,hr d,h⟩
    · exact ⟨b,h⟩
    exact ⟨c,h⟩
  have hj : (R b x ∧ R x b) ∨ (R c x ∧ R x c) ∨ (R b a ∧ R d b ∧ R c x) ∨
      (R d c ∧ R c a ∧ R x b) ∨
      ((R a x ∨ (R b a ∧ R b x) ∨ (R c a ∧ R c x)) ∧
       (R x d ∨ (R d b ∧ R x b) ∨ (R d c ∧ R x c))) := by
    rcases hax with ax|bx|cx <;> rcases hxb with xb|xc|xd
    · exact (h₁ ax xb).elim
    · exact .inr (.inr (.inr (.inr ⟨.inl ax,.inr (.inr ⟨hd'.resolve_left (h₄ ax xc),xc⟩)⟩)))
    · exact .inr (.inr (.inr (.inr ⟨.inl ax,.inl xd⟩)))
    · exact .inl ⟨bx,xb⟩
    · exact (h₂ bx xc).elim
    · have ba := ha.resolve_right fun ca => h₅ ca bx xd
      exact .inr (.inr (.inr (.inr ⟨.inr (.inl ⟨ba,bx⟩),.inl xd⟩)))
    · right; right
      rcases hd' with db|dc
      · rcases ha with ba|ca
        · exact .inl ⟨ba,db,cx⟩
        exact .inr (.inr ⟨.inr (.inr ⟨ca,cx⟩),.inr (.inl ⟨db,xb⟩)⟩)
      exact .inr (.inl ⟨dc,ha.resolve_left (h₆ dc cx xb),xb⟩)
    · exact .inr (.inl ⟨cx,xc⟩)
    exact (h₃ cx xd).elim
  exact hj.imp_right fun h => h.imp_right fun h => h.imp_right fun h =>
    h.imp_right fun h => ⟨hp h.1,hq h.2⟩

/-- Each order gives a tour of all matched pairs with cost at most one. -/
theorem short_orders {I : Type} [Fintype I] [DecidableEq I] (R : I → I → Prop)
    (hn : 2 ≤ Fintype.card I) (hn' : Fintype.card I ≤ 5)
    (hr : ∀ i, R i i)
    (hc : ∀ S : Finset I, S.Nonempty → S ≠ univ → ∃ i ∈ S, ∃ j ∉ S, R i j) :
    (Fintype.card I = 2 ∧ ∃ a b, a ≠ b ∧ R a b) ∨
    (Fintype.card I = 3 ∧ ∃ a b c, [a,b,c].Nodup ∧ R a b ∧ R b c) ∨
    (Fintype.card I = 4 ∧ ∃ a b c d, [a,b,c,d].Nodup ∧
      ((R a b ∧ R b c ∧ R c d) ∨
      (R a b ∧ R b c ∧ R c b ∧ R b d))) ∨
    (Fintype.card I = 5 ∧ ∃ a b c d x, [a,b,c,d,x].Nodup ∧
      ((R a b ∧ R b c ∧ R c d ∧ R d x) ∨
      (R a b ∧ R b c ∧ R c d ∧ R b x ∧ R x b) ∨
      (R a b ∧ R b c ∧ R c d ∧ R c x ∧ R x c) ∨
      (R a b ∧ R b a ∧ R b c ∧ R d b ∧ R c d ∧ R c x) ∨
      (R d c ∧ R c d ∧ R b c ∧ R c a ∧ R a b ∧ R x b) ∨
      (R a b ∧ R b c ∧ R c d ∧ (∃ y, R y a ∧ R y x) ∧ (∃ z, R d z ∧ R x z)) ∨
      (∀ i, R b i ∧ R i b))) := by
  classical
  obtain ⟨v⟩ : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  by_cases h₂ : Fintype.card I = 2
  · obtain ⟨a,ha,b,hb,hab⟩ := hc {v} (singleton_nonempty v)
      (fun h => by have := congrArg card h; simp [h₂] at this)
    simp only [mem_singleton] at ha hb
    exact .inl ⟨h₂,a,b,by subst a; exact Ne.symm hb,hab⟩
  right
  obtain ⟨a,b,c,hd,hab,hbc⟩ := three_vertex_path R (by omega) hc
  by_cases h₃ : Fintype.card I = 3
  · exact .inl ⟨h₃,a,b,c,hd,hab,hbc⟩
  right
  by_cases h₄ : ∃ a b c d, [a,b,c,d].Nodup ∧ R a b ∧ R b c ∧ R c d
  · obtain ⟨a,b,c,d,h₀,h₁,h₂,h₃⟩ := h₄
    by_cases h : Fintype.card I = 4
    · exact .inl ⟨h,a,b,c,d,h₀,.inl ⟨h₁,h₂,h₃⟩⟩
    have hn5 : Fintype.card I = 5 := by omega
    refine .inr ⟨hn5,?_⟩
    by_cases h₅ : ∃ a b c d x, [a,b,c,d,x].Nodup ∧ R a b ∧ R b c ∧ R c d ∧ R d x
    · obtain ⟨i,j,u,w,x,hij,h⟩ := h₅
      exact ⟨i,j,u,w,x,hij,.inl h⟩
    obtain ⟨x,hx⟩ := extend_labels _ h₀ (by simp [hn5])
    have hx' : [a,b,c,d,x].Nodup := by simp at hx ⊢; clear * - hx; tauto
    refine ⟨a,b,c,d,x,hx',.inr ?_⟩
    rcases four_vertex_path R hn5 hr hc a b c d x hx' h₁ h₂ h₃ h₅ with
      h | h | ⟨hba,hdb,hcx⟩ | ⟨hdc,hca,hxb⟩ | h
    · exact .inl ⟨h₁,h₂,h₃,h⟩
    · exact .inr (.inl ⟨h₁,h₂,h₃,h⟩)
    · exact .inr (.inr (.inl ⟨h₁,hba,h₂,hdb,h₃,hcx⟩))
    · exact .inr (.inr (.inr (.inl ⟨hdc,h₃,h₂,hca,h₁,hxb⟩)))
    exact .inr (.inr (.inr (.inr (.inl ⟨h₁,h₂,h₃,h⟩))))
  obtain ⟨b,hb⟩ := short_star R (by omega) hr hc h₄
  obtain ⟨c,hc'⟩ := extend_labels [b] (by simp) (by simp; omega)
  obtain ⟨a,ha⟩ := extend_labels _ hc' (by simp; omega)
  obtain ⟨d,hd⟩ := extend_labels _ ha (by simp; omega)
  by_cases h : Fintype.card I = 4
  · have hdup : [a,b,c,d].Nodup := by simp at hd ⊢; clear * - hd; tauto
    exact .inl ⟨h,a,b,c,d,hdup,.inr ⟨(hb a).2,(hb c).1,(hb c).2,(hb d).1⟩⟩
  obtain ⟨x,hx⟩ := extend_labels _ hd (by simp; omega)
  have hdup : [a,b,c,d,x].Nodup := by simp at hx ⊢; clear * - hx; tauto
  exact .inr ⟨by omega,a,b,c,d,x,hdup,.inr (.inr (.inr (.inr (.inr (.inr hb)))))⟩

#print axioms short_orders
end HalfCuts
