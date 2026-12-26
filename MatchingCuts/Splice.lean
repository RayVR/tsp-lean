import MatchingCuts.Five

/-!
# Join two responses on a common set of links

An edge between the children has opposite port classes and opposite
head choices. The colors agree. A mixed set of five internal links
passes the stronger coverage test at the parent.
-/

namespace RailBridge.Paired.Ten
open Finset
noncomputable section

open Uniform

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {z : V → Bool} {C X A B Y : Finset V} {F T : Finset E}

def LocalPair (g : E → V × V) (C : Finset V) (f : E → Bool) :=
  ∀ v ∈ C, ∀ b, (color f b ∩ star g v).card = 2

def Extends (g : E → V × V) (z : V → Bool) (C : Finset V) (T : Finset E) :=
  ∃ f : E → Bool, Responds g z C T f ∧ LocalPair g C f ∧ Covers g C f

def Solvable (g : E → V × V) (z : V → Bool) (C : Finset V) :=
  ∀ T : Finset E, Protected g z C T → Extends g z C T

variable {f f₁ f₂ : E → Bool}

omit [Fintype V] in
theorem LocalPair.same (h : LocalPair g A f) {v : V} (hv : v ∈ A)
    (he : ∀ e ∈ contacts g A, f₁ e = f e) (b : Bool) :
    (color f₁ b ∩ star g v).card = 2 := by
  rw [← h v hv b]
  congr 1
  ext e
  by_cases ha : e ∈ star g v
  · simp [color,he e (mem_biUnion.mpr ⟨v,hv,ha⟩)]
  simp [ha]

omit [Fintype V] in
theorem touching {e : E} (he : e ∈ border g A) : e ∈ contacts g A := by
  rw [mem_border] at he
  exact mem_contacts.mpr ⟨fun h => he (by rw [h]),by tauto⟩

omit [Fintype V] in
theorem on_each_side (ha : A ⊆ C) {e : E}
    (h₁ : e ∈ contacts g A) (h₂ : e ∈ contacts g (C \ A)) :
    e ∈ border g A \ border g C := by
  have hx : (g e).1 ∈ A → (g e).1 ∈ C := fun h => ha h
  have hy : (g e).2 ∈ A → (g e).2 ∈ C := fun h => ha h
  simp only [mem_sdiff,mem_contacts,mem_border] at h₁ h₂ ⊢
  tauto

omit [Fintype V] in
theorem outside_touch (ha : A ⊆ C) {e : E} (he : e ∈ border g C)
    (hv : e ∈ contacts g A) : e ∈ border g A := by
  have hx : (g e).1 ∈ A → (g e).1 ∈ C := fun h => ha h
  have hy : (g e).2 ∈ A → (g e).2 ∈ C := fun h => ha h
  simp only [mem_contacts,mem_border] at he hv ⊢
  tauto

omit [Fintype V] in
private theorem port_agree (hz : ∀ e, z (g e).1 ≠ z (g e).2) (ha : A ⊆ C)
    {I : Finset E} (ht : T ⊆ border g C)
    (h₁ : Responds g z A (T ∩ border g A ∪ I) f₁)
    (h₂ : Responds g z (C \ A) (T ∩ border g (C \ A) ∪ ((border g A \ border g C) \ I)) f₂)
    {e : E} (he : e ∈ border g A \ border g C) : f₁ e = f₂ e := by
  have he' : e ∈ border g (C \ A) \ border g C := by rw [inner_edges g ha]; exact he
  have p := h₁ e (mem_sdiff.mp he).1
  have q := h₂ e (mem_sdiff.mp he').1
  rw [along_links g ht he] at p
  rw [link_class hz ha he,along_links g ht he',mem_sdiff,and_iff_right he] at q
  generalize shade g z A e = b at p q
  generalize f₁ e = x at p ⊢
  generalize f₂ e = y at q ⊢
  cases b <;> cases x <;> cases y <;> simp at p q ⊢ <;> tauto

omit [Fintype V] in
private theorem to_parent (ha : A ⊆ C) {I : Finset E} (hi : I ⊆ border g A \ border g C)
    (hf : Responds g z A (T ∩ border g A ∪ I) f₁)
    (he : ∀ e ∈ contacts g A, f e = f₁ e) {e : E}
    (h : e ∈ border g C) (hv : e ∈ contacts g A) :
    f e = shade g z C e ↔ e ∈ T := by
  have hh := outside_touch ha h hv
  have hn : e ∉ I := fun h' => (mem_sdiff.mp (hi h')).2 h
  rw [he e hv,← shade_mono ha hh h,hf e hh]
  simp [hh,hn]

omit [Fintype V] in
private theorem link_colors {I : Finset E}
    (hi : I ⊆ border g A \ border g C) (ht : T ⊆ border g C)
    (hm : ∀ b : Bool, I ≠ (border g A \ border g C).filter (fun e => shade g z A e = b))
    (hf : Responds g z A (T ∩ border g A ∪ I) f) (b : Bool) :
    ∃ e ∈ border g A \ border g C, f e = b := by
  by_contra! h
  apply hm (!b)
  ext e
  by_cases he : e ∈ border g A \ border g C
  · have hn := h e he
    have heq : f e = !b := by
      generalize f e = x at hn ⊢
      cases b <;> cases x <;> simp_all
    have hh := hf e (mem_sdiff.mp he).1
    rw [along_links g ht he,heq] at hh
    simp only [mem_filter,he,true_and,← hh,eq_comm]
  exact iff_of_false (fun h' => he (hi h')) fun h' => he (mem_filter.mp h').1

theorem solve_split (hz : ∀ e, z (g e).1 ≠ z (g e).2)
    (hw : CutBound g) (hm : MatchingCuts g) (hc : Major g C) (ha : Half g C A)
    (ha₁ : Solvable g z A) (ha₂ : Solvable g z (C \ A)) : Solvable g z C := by
  intro T ht
  have hl (e) : (g e).1 ≠ (g e).2 := fun h => hz e (congrArg z h)
  obtain ⟨I,hi,hp,hq,hs⟩ := five_choices hz hw hm hc ha ht
  obtain ⟨a,ha',hd,hA⟩ := ha₁ _ hp
  obtain ⟨b,hb',he,hB⟩ := ha₂ _ hq
  let f (e) := if e ∈ contacts g A then a e else b e
  have hf (e) (h : e ∈ contacts g A) : f e = a e := if_pos h
  have hf' (e) (h : e ∈ contacts g (C \ A)) : f e = b e := by
    by_cases h₁ : e ∈ contacts g A
    · exact (hf _ h₁).trans (port_agree hz ha.1.1 ht.1.1 ha' hb' (on_each_side ha.1.1 h₁ h))
    exact if_neg h₁
  have hr : Responds g z C T f := by
    intro e h
    by_cases he : e ∈ contacts g A
    · exact to_parent ha.1.1 hi ha' hf h he
    have hs : (border g A \ border g C) \ I ⊆ border g (C \ A) \ border g C := by
      rw [inner_edges g ha.1.1]
      exact sdiff_subset
    have hh := touching h
    apply to_parent sdiff_subset hs hb' hf' h
    simp only [mem_contacts,mem_sdiff] at hh he ⊢
    tauto
  refine ⟨f,hr,?_,two_sides_cover hl hw hm hc ha ht.1 hr (hA.congr hf) (hB.congr hf') ?_⟩
  · intro v hv c
    by_cases h : v ∈ A
    · exact hd.same h hf c
    exact he.same (mem_sdiff.mpr ⟨hv,h⟩) hf' c
  intro c
  obtain ⟨e,h,hc⟩ := link_colors hi ht.1.1 hs ha' c
  exact ⟨e,h,(hf e (touching (mem_sdiff.mp h).1)).trans hc⟩

#print axioms solve_split

end
end RailBridge.Paired.Ten
