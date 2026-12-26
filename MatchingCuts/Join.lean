import MatchingCuts.Assign

/-!
# Join local colors

Each assigned edge takes its color from its unique child.
A child at the other end gives the same answer. A parent port
without a head uses the opposite color.
-/

namespace RailBridge.Paired.Ten
open Finset
noncomputable section

open Uniform

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {z : V → Bool} {C X A B Y : Finset V} {F T : Finset E}

omit [Fintype V] in
theorem distinct_classes (hz : ∀ e, z (g e).1 ≠ z (g e).2) (hd : Disjoint X Y)
    {e : E} (hx : e ∈ contacts g X) (hy : e ∈ contacts g Y) :
    e ∈ border g X ∧ e ∈ border g Y ∧ shade g z X e ≠ shade g z Y e := by
  have h₁ : ¬ ((g e).1 ∈ X ∧ (g e).1 ∈ Y) := fun h => disjoint_left.mp hd h.1 h.2
  have h₂ : ¬ ((g e).2 ∈ X ∧ (g e).2 ∈ Y) := fun h => disjoint_left.mp hd h.1 h.2
  rw [mem_contacts] at hx hy
  refine ⟨mem_border.mpr (by tauto),mem_border.mpr (by tauto),?_⟩
  unfold shade
  by_cases h : (g e).1 ∈ X
  · rw [if_pos h,if_neg (show (g e).1 ∉ Y by tauto)]
    exact hz e
  rw [if_neg h,if_pos (show (g e).1 ∈ Y by tauto)]
  exact (hz e).symm

theorem same_bool {a b c : Bool} (ha : a ≠ c) (hb : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

omit [Fintype V] in
theorem join_parts (hz : ∀ e, z (g e).1 ≠ z (g e).2)
    (P : Finpartition C) {L : Finset V → Finset E} {a : Finset V → E → Bool}
    (hu : P.parts.biUnion L = inside g C ∪ T)
    (hd : (P.parts : Set (Finset V)).PairwiseDisjoint L)
    (hs : ∀ X ∈ P.parts, L X ⊆ contacts g X)
    (hr : ∀ X ∈ P.parts, Responds g z X (L X ∩ border g X) (a X)) :
    ∃ f : E → Bool, Responds g z C T f ∧
      ∀ X ∈ P.parts, ∀ e ∈ contacts g X, f e = a X e := by
  have hl (e) : (g e).1 ≠ (g e).2 := fun h => hz e (congrArg z h)
  have h (e) : ∃ b : Bool, (e ∈ border g C → (b = shade g z C e ↔ e ∈ T)) ∧
      ∀ X ∈ P.parts, e ∈ contacts g X → b = a X e := by
    by_cases he : e ∈ inside g C ∪ T
    · obtain ⟨X,hx,hL⟩ := mem_biUnion.mp (show e ∈ P.parts.biUnion L by rwa [hu])
      have hc := hs X hx hL
      refine ⟨a X e,fun hb => ?_,fun Y hy hy' => ?_⟩
      · have hb' := outside_touch (P.subset hx) hb hc
        have ht := (mem_union.mp he).resolve_left (fun h => disjoint_left.mp (border_disjoint g C) h hb)
        rw [← shade_mono (P.subset hx) hb' hb,hr X hx e hb']
        simp [ht,hL,hb']
      by_cases hxy : X = Y
      · rw [hxy]
      obtain ⟨h₁,h₂,h'⟩ := distinct_classes hz (P.disjoint hx hy hxy) hc hy'
      rw [(hr X hx e h₁).mpr (mem_inter.mpr ⟨hL,h₁⟩)]
      exact same_bool h' (fun hh => disjoint_left.mp (hd hx hy hxy) hL
        (mem_inter.mp ((hr Y hy e h₂).mp hh)).1)
    have ht : e ∉ T := fun h => he (mem_union_right _ h)
    refine ⟨!(shade g z C e),fun _ => by simp [ht],fun X hx hc => ?_⟩
    have hv : e ∈ contacts g C := mem_contacts.mpr ⟨hl e,(mem_contacts.mp hc).2.imp
      (fun h => P.subset hx h) (fun h => P.subset hx h)⟩
    rw [contacts_eq hl] at hv
    have hb := (mem_union.mp hv).resolve_left (fun h => he (mem_union_left _ h))
    have hb' := outside_touch (P.subset hx) hb hc
    apply same_bool (c := shade g z C e) (by simp)
    rw [← shade_mono (P.subset hx) hb' hb]
    intro hh
    apply he
    rw [← hu]
    exact mem_biUnion.mpr ⟨X,hx,(mem_inter.mp ((hr X hx e hb').mp hh)).1⟩
  choose f hf hf' using h
  exact ⟨f,hf,fun X hx e he => hf' e X hx he⟩

#print axioms join_parts

private theorem single_child (hg : Quartic g) (z : V → Bool) (hx : X.card = 1)
    (hs : F ⊆ contacts g X) (hn : F.card = 2 * X.card) :
    Extends g z X (F ∩ border g X) := by
  obtain ⟨v,rfl⟩ := card_eq_one.mp hx
  simp only [contacts,singleton_biUnion] at hs
  simp only [card_singleton,mul_one] at hn
  let f (e : E) := if e ∈ F then z v else !(z v)
  refine ⟨f,?_,?_,?_⟩
  · intro e he
    have hh : shade g z {v} e = z v := by
      have h := mem_border.mp he
      unfold shade
      split
      · next h' => rw [mem_singleton.mp h']
      next h' => rw [mem_singleton.mp (show (g e).2 ∈ ({v} : Finset V) by tauto)]
    by_cases h : e ∈ F <;> simp [f,h,he,hh]
  · intro w hw b
    obtain rfl := mem_singleton.mp hw
    by_cases hb : b = z w
    · have he : color f b ∩ star g w = F := by
        ext e
        by_cases h : e ∈ F
        · simp [color,f,h,hb,hs h]
        simp [color,f,h,hb]
      rw [he,hn]
    have hb' : b = !(z w) := same_bool hb (by simp)
    have he : color f b ∩ star g w = star g w \ F := by
      ext e
      by_cases h : e ∈ F <;> simp [color,f,h,hb,hb']
    rw [he,card_sdiff hs,hg.degree,hn]
  intro A ha h
  have := card_le_card ha
  rw [card_singleton] at this
  have := h.1
  omega

theorem solve_direct (hg : Quartic g) (hz : ∀ e, z (g e).1 ≠ z (g e).2)
    (hw : CutBound g) (hm : MatchingCuts g) (hc : Major g C)
    (hn : ∀ A, ¬ Half g C A)
    (ih : ∀ X, X ⊂ C → Major g X → Solvable g z X) : Solvable g z C := by
  intro T ht
  have hl (e) : (g e).1 ≠ (g e).2 := fun h => hz e (congrArg z h)
  obtain ⟨P,hp,ha⟩ := direct_parts hg hl hw hm hc hn
  obtain ⟨L,hu,hd,hL⟩ := assign_reserved hg hl hw hm hc ht.1 P hp
  have lift (X) (hx : X ∈ P.parts) : Extends g z X (L X ∩ border g X) := by
    obtain ⟨hs,he,h|⟨h,hx',ht'⟩⟩ := hL X hx
    · exact single_child hg z h hs he
    exact ih X h hx' _ ht'
  unfold Extends at lift
  choose! a hr he hh using lift
  obtain ⟨f,hf,hf'⟩ := join_parts hz P hu hd (fun X hx => (hL X hx).1) hr
  refine ⟨f,hf,?_,?_⟩
  · intro v hv
    obtain ⟨X,hx,hv'⟩ := P.exists_mem hv
    exact (he X hx).same hv' (hf' X hx)
  intro Y hy h b
  by_cases heq : Y = C
  · subst Y
    obtain ⟨e,hb,he⟩ := both_classes ht.1 hf b
    exact ⟨e,hb,he,by simp [traceOn,hc.2.2]⟩
  have hs : Y ⊂ C := ⟨hy,fun h' => heq (Subset.antisymm hy h')⟩
  obtain ⟨X,hx,hy'⟩ := ha Y hs h
  obtain ⟨e,hb,he,_⟩ := ((hh X hx).congr (hf' X hx)) Y hy' h b
  exact ⟨e,hb,he,fun h' => (hn Y ⟨hs,h,h'⟩).elim⟩

/-- All protected choices extend, also when smaller cuts cross. -/
theorem solve_matching (hg : Quartic g) (hz : ∀ e, z (g e).1 ≠ z (g e).2)
    (hw : CutBound g) (hm : MatchingCuts g) (hc : Major g C) : Solvable g z C := by
  have hl (e) : (g e).1 ≠ (g e).2 := fun h => hz e (congrArg z h)
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases h : ∃ A, Half g C A
    · obtain ⟨A,ha⟩ := h
      have hb := ha.other hl hw hm hc
      exact solve_split hz hw hm hc ha (ih A ha.1 ha.2.1) (ih _ hb.1 hb.2.1)
    exact solve_direct hg hz hw hm hc (fun A ha => h ⟨A,ha⟩) ih

#print axioms solve_matching

end
end RailBridge.Paired.Ten
