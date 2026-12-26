import MatchingCuts.Slots

/-!
# Two intermediate cuts

In the difference between a child and its parent, let A contain
all vertices that touch a selected edge. The cuts that add A or
omit A have total size at most twenty plus twice the number of
omitted edges at A.
-/

namespace RailBridge.Paired.Ten
open Finset
noncomputable section

open Uniform

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {z : V → Bool} {C X A B Y : Finset V} {F T : Finset E}

def Active (g : E → V × V) (F : Finset E) (C X A : Finset V) :=
  A ⊆ C \ X ∧ ∀ v ∈ C, v ∉ X → ∀ e ∈ F, e ∈ star g v → v ∈ A

omit [Fintype V] [DecidableEq E] in
theorem Active.selected (h : Active g F C X A) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hx : X ⊆ C) {e : E} (he : e ∈ F) :
    (e ∈ border g (C \ A) ↔ e ∈ border g X) ∧
    (e ∈ border g (X ∪ A) ↔ e ∈ border g C) := by
  have hv (v) (hs : e ∈ star g v) : (v ∈ C \ A ↔ v ∈ X) ∧ (v ∈ X ∪ A ↔ v ∈ C) := by
    have ht : v ∈ A → v ∈ C ∧ v ∉ X := fun ha => mem_sdiff.mp (h.1 ha)
    have hc : v ∈ X → v ∈ C := fun hh => hx hh
    have ha : v ∈ C → v ∉ X → v ∈ A := fun hv hn => h.2 v hv hn e he hs
    simp only [mem_sdiff,mem_union]
    tauto
  simp only [mem_border,(hv _ (star_left hl e)).1,(hv _ (star_right hl e)).1,
    (hv _ (star_left hl e)).2,(hv _ (star_right hl e)).2,and_self,iff_self]

omit [Fintype V] in
theorem missed {e : E} (hl : ∀ e, (g e).1 ≠ (g e).2) (he : e ∉ F)
    (hn : e ∉ contacts g A \ F) :
    (e ∈ border g (C \ A) ↔ e ∈ border g C) ∧
    (e ∈ border g (X ∪ A) ↔ e ∈ border g X) := by
  have ht : e ∉ contacts g A := fun h => hn (mem_sdiff.mpr ⟨h,he⟩)
  have ha : (g e).1 ∉ A := fun h => ht (mem_contacts.mpr ⟨hl e,.inl h⟩)
  have hb : (g e).2 ∉ A := fun h => ht (mem_contacts.mpr ⟨hl e,.inr h⟩)
  simp [mem_border,ha,hb]

theorem Active.either_side (h : Active g F C X A) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hx : Direct g C X) (hc : Major g C) (hj : (contacts g A \ F).card ≤ 1) :
    A = ∅ ∨ A = C \ X := by
  have h₁ : border g (C \ A) ⊆ (F ∩ border g X) ∪ (border g C \ F) ∪ (contacts g A \ F) := by
    intro e hb
    by_cases he : e ∈ F
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr
        ⟨he,(h.selected hl hx.1.1 he).1.mp hb⟩))
    by_cases hn : e ∈ contacts g A \ F
    · exact mem_union_right _ hn
    exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr
      ⟨(missed (X := X) hl he hn).1.mp hb,he⟩))
  have h₂ : border g (X ∪ A) ⊆ (F ∩ border g C) ∪ (border g X \ F) ∪ (contacts g A \ F) := by
    intro e hb
    by_cases he : e ∈ F
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr
        ⟨he,(h.selected hl hx.1.1 he).2.mp hb⟩))
    by_cases hn : e ∈ contacts g A \ F
    · exact mem_union_right _ hn
    exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr
      ⟨(missed (C := C) hl he hn).2.mp hb,he⟩))
  by_contra! hbad
  obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr hbad.1
  obtain ⟨w,hw,hw'⟩ := not_subset.mp (fun ha => hbad.2 (Subset.antisymm h.1 ha))
  obtain ⟨hc',hn⟩ := mem_sdiff.mp (h.1 hv)
  obtain ⟨hw,hx'⟩ := mem_sdiff.mp hw
  have hl₁ := hx.2.2.2 (C \ A) ⟨fun u hu => mem_sdiff.mpr ⟨hx.1.1 hu,
    fun hu' => (mem_sdiff.mp (h.1 hu')).2 hu⟩,fun hh => hx' (hh (mem_sdiff.mpr ⟨hw,hw'⟩))⟩
    ⟨sdiff_subset,fun hh => (mem_sdiff.mp (hh hc')).2 hv⟩
  have hl₂ := hx.2.2.2 (X ∪ A) ⟨subset_union_left,fun hh => hn (hh (mem_union_right _ hv))⟩
    ⟨union_subset hx.1.1 (h.1.trans sdiff_subset),fun hh =>
      (mem_union.mp (hh hw)).elim hx' hw'⟩
  have h₃ := (card_le_card h₁).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have h₄ := (card_le_card h₂).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have h₅ := card_sdiff_add_card_inter (border g C) F
  have h₆ := card_sdiff_add_card_inter (border g X) F
  rw [inter_comm] at h₅ h₆
  have := hc.2.2
  have := hx.2.1.2.2
  omega



/-- The two extreme positions both force the forbidden four-set. -/
theorem Active.enough (h : Active g F C X A) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hx : Direct g C X) (hc : Major g C) (ht : (F ∩ border g C).card ≤ 5)
    (hj : 4 + (contacts g A \ F).card ≤ (F ∩ border g C).card)
    (he : 4 + (contacts g A \ F).card = (F ∩ border g C).card → Ends g F C X) :
    False := by
  have hd := hx.2.2.1
  rcases h.either_side hl hx hc (by omega) with ha|ha
  · subst A
    have hn : F ∩ border g X = F ∩ border g C := by
      ext e
      by_cases hh : e ∈ F
      · simpa [hh] using (h.selected hl hx.1.1 hh).1.symm
      simp [hh]
    have hs : F ∩ border g X ⊆ traceOn g C X := by
      intro e hh
      exact mem_inter.mpr ⟨(mem_inter.mp hh).2,(mem_inter.mp (hn ▸ hh : e ∈ F ∩ border g C)).2⟩
    have := card_le_card hs
    have := congrArg Finset.card hn
    rcases he (by omega) with ⟨h₁,_⟩|⟨_,h₂⟩
    · omega
    exact h₂ (eq_of_subset_of_card_le hs (by omega))
  have ha' : X ∪ A = C := by rw [ha,union_sdiff_of_subset hx.1.1]
  have ha'' : C \ A = X := by rw [ha,relative_twice hx.1.1]
  have h₁ : border g C \ F ⊆ traceOn g C X ∪ (contacts g A \ F) := by
    intro e hh
    obtain ⟨hb,hf⟩ := mem_sdiff.mp hh
    by_cases hj' : e ∈ contacts g A \ F
    · exact mem_union_right _ hj'
    have hb' := (missed (C := C) (X := X) hl hf hj').2
    rw [ha'] at hb'
    exact mem_union_left _ (mem_inter.mpr ⟨hb'.mp hb,hb⟩)
  have h₂ : border g X \ F ⊆ traceOn g C X ∪ (contacts g A \ F) := by
    intro e hh
    obtain ⟨hb,hf⟩ := mem_sdiff.mp hh
    by_cases hj' : e ∈ contacts g A \ F
    · exact mem_union_right _ hj'
    have hb' := (missed (C := C) (X := X) hl hf hj').1
    rw [ha''] at hb'
    exact mem_union_left _ (mem_inter.mpr ⟨hb,hb'.mp hb⟩)
  have h₃ := card_le_card h₁
  have h₄ := card_le_card h₂
  have h₅ := card_union_le (traceOn g C X) (contacts g A \ F)
  have h₆ := card_sdiff_add_card_inter (border g C) F
  have h₇ := card_sdiff_add_card_inter (border g X) F
  rw [inter_comm] at h₆ h₇
  have := hc.2.2
  have := hx.2.1.2.2
  rcases he (by omega) with ⟨_,hne⟩|⟨h',_⟩
  · apply hne
    refine (eq_of_subset_of_card_le ?_ (by omega)).symm
    have heq := eq_of_subset_of_card_le h₁ (by omega)
    intro e hh
    have hu : e ∈ border g C \ F := heq.symm ▸ mem_union_left _ hh
    exact mem_sdiff.mpr ⟨(mem_inter.mp hh).1,(mem_sdiff.mp hu).2⟩
  omega

#print axioms Active.enough

end
end RailBridge.Paired.Ten
