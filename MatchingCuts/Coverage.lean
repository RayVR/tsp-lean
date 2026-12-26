import MatchingCuts.Halves

/-!
# Which colors must reach a subshore

A subshore that uses five outer ports must see each color on its
five internal links. A crossing cut then has a witness on those
links in one of the two children.
-/

namespace RailBridge.Paired.Ten
open Finset
noncomputable section

open Uniform

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {z : V → Bool} {C X A B Y : Finset V} {F T : Finset E}

def Responds (g : E → V × V) (z : V → Bool) (X : Finset V) (T : Finset E)
    (f : E → Bool) :=
  ∀ e ∈ border g X, f e = shade g z X e ↔ e ∈ T

def Covers (g : E → V × V) (C : Finset V) (f : E → Bool) :=
  ∀ X, X ⊆ C → Major g X → ∀ b : Bool,
    ∃ e ∈ border g X, f e = b ∧ ((traceOn g C X).card = 5 → e ∉ border g C)

variable {f : E → Bool}

omit [Fintype V] [DecidableEq E] in
theorem both_classes (h : Mixed g z C T) (hf : Responds g z C T f) (b : Bool) :
    ∃ e ∈ border g C, f e = b := by
  by_contra! hn
  apply h.2.2 (!b)
  ext e
  by_cases he : e ∈ border g C
  · have hm : f e = !b := by
      have := hn e he
      cases h' : f e <;> cases b <;> simp_all only [ne_eq,not_true_eq_false,Bool.not_true,
        Bool.not_false,not_false_eq_true]
    rw [← hf e he,hm,ports,mem_filter]
    simp [he,eq_comm]
  have ht : e ∉ T := fun ht => he (h.1 ht)
  simp [ports,he,ht]

theorem Covers.congr (h : Covers g C f) {f' : E → Bool}
    (he : ∀ e ∈ contacts g C, f' e = f e) : Covers g C f' := by
  intro X hx ha b
  obtain ⟨e,hb,hc,hd⟩ := h X hx ha b
  refine ⟨e,hb,(he e ?_).trans hc,hd⟩
  rw [mem_border] at hb
  refine mem_contacts.mpr ⟨fun hh => hb (by rw [hh]),?_⟩
  exact (show (g e).1 ∈ X ∨ (g e).2 ∈ X by tauto).imp (fun h' => hx h') (fun h' => hx h')

private theorem internal_cross (hl : ∀ e, (g e).1 ≠ (g e).2) (hw : CutBound g) (hm : MatchingCuts g)
    (hc : Major g C) (ha : Half g C A) (h : Covers g A f)
    (hx : X ⊆ C) (hX : Major g X) (hi : ¬ Disjoint A X) (hna : ¬ A ⊆ X) (hnx : ¬ X ⊆ A)
    (b : Bool) : ∃ e ∈ border g X, f e = b ∧ e ∉ border g C := by
  have hs := ha.1.1
  have ho := hc.2.1.trans (card_le_card (other_subset (union_subset hs hx)))
  obtain ⟨_,_,hD,_,hd⟩ := crossing hl hw hm ha.2.1 hX hi hna hnx ho
  have hp : A \ X ⊂ A := by
    obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp hi
    exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hv)).2 hv'⟩
  have hy : traceOn g C A ⊆ traceOn g A (A \ X) := by
    intro e he
    obtain ⟨he,hc'⟩ := mem_inter.mp he
    have ht := disjoint_left.mp hd he
    refine mem_inter.mpr ⟨?_,he⟩
    have h₁ : (g e).1 ∈ X → (g e).1 ∈ C := fun h => hx h
    have h₂ : (g e).2 ∈ X → (g e).2 ∈ C := fun h => hx h
    simp only [mem_border,mem_sdiff] at ht he hc' ⊢
    tauto
  have hn : (traceOn g A (A \ X)).card = 5 :=
    le_antisymm (common_le hl hw hm ha.2.1 hD hp) (ha.2.2.symm.le.trans (card_le_card hy))
  obtain ⟨e,he,hb,hm⟩ := h _ hp.1 hD b
  have hm := hm hn
  have hw : e ∈ border g X := by
    simp only [mem_border,mem_sdiff] at he hm ⊢
    tauto
  refine ⟨e,hw,hb,fun he' => hm ?_⟩
  exact (mem_inter.mp (trace_mono g hp.1 hs (mem_inter.mpr ⟨he,he'⟩))).1

private theorem inherit_side (hl : ∀ e, (g e).1 ≠ (g e).2) (hw : CutBound g) (hm : MatchingCuts g)
    (ha : Half g C A) (h : Covers g A f) (hi : ∀ b, ∃ e ∈ border g A \ border g C, f e = b)
    (hx : X ⊆ A) (hX : Major g X) (b : Bool) :
    ∃ e ∈ border g X, f e = b ∧ ((traceOn g C X).card = 5 → e ∉ border g C) := by
  by_cases hs : A ⊆ X
  · rw [Subset.antisymm hx hs]
    obtain ⟨e,he,hb⟩ := hi b
    exact ⟨e,(mem_sdiff.mp he).1,hb,fun _ => (mem_sdiff.mp he).2⟩
  obtain ⟨e,he,hb,hc⟩ := h _ hx hX b
  have hsub : traceOn g C X ⊆ traceOn g A X := by
    intro e' he'
    exact mem_inter.mpr ⟨(mem_inter.mp he').1,(mem_inter.mp (trace_mono g hx ha.1.1 he')).1⟩
  refine ⟨e,he,hb,fun h' he' => hc ?_ (mem_inter.mp (hsub (mem_inter.mpr ⟨he,he'⟩))).2⟩
  exact le_antisymm (common_le hl hw hm ha.2.1 hX ⟨hx,hs⟩) (h'.symm.le.trans (card_le_card hsub))

theorem two_sides_cover (hl : ∀ e, (g e).1 ≠ (g e).2) (hw : CutBound g) (hm : MatchingCuts g)
    (hc : Major g C) (ha : Half g C A) (ht : Mixed g z C T) (he : Responds g z C T f)
    (h₁ : Covers g A f) (h₂ : Covers g (C \ A) f)
    (hi : ∀ b, ∃ e ∈ border g A \ border g C, f e = b) : Covers g C f := by
  intro X hx hX b
  by_cases h : C ⊆ X
  · rw [Subset.antisymm hx h]
    obtain ⟨e,hb,he'⟩ := both_classes ht he b
    exact ⟨e,hb,he',by rw [trace_self,hc.2.2]; simp⟩
  have hb := ha.other hl hw hm hc
  by_cases hx₁ : X ⊆ A
  · exact inherit_side hl hw hm ha h₁ hi hx₁ hX b
  by_cases hx₂ : X ⊆ C \ A
  · exact inherit_side hl hw hm hb h₂ (by rw [inner_edges g ha.1.1]; exact hi) hx₂ hX b
  suffices hj : ∃ e ∈ border g X, f e = b ∧ e ∉ border g C by
    obtain ⟨e,he,hv,he'⟩ := hj
    exact ⟨e,he,hv,fun _ => he'⟩
  by_cases hs : A ⊆ X
  · apply internal_cross hl hw hm hc hb h₂ hx hX _ _ hx₂
    · exact fun hd => hx₁ fun v hv => by
        by_contra hn
        exact disjoint_left.mp hd (mem_sdiff.mpr ⟨hx hv,hn⟩) hv
    exact fun h' => h fun v hv => by
      by_cases ha' : v ∈ A
      · exact hs ha'
      exact h' (mem_sdiff.mpr ⟨hv,ha'⟩)
  apply internal_cross hl hw hm hc ha h₁ hx hX _ hs hx₁
  exact fun hd => hx₂ fun _ hv => mem_sdiff.mpr ⟨hx hv,disjoint_left.mp hd.symm hv⟩

#print axioms two_sides_cover

end
end RailBridge.Paired.Ten
