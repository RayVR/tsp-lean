import MatchingCuts.Halves

/-!
# Regions without a split into five and five ports

Maximal proper shores of size ten cannot overlap in this case.
Here size refers to the cut. Every strict intermediate cut has
twelve or more edges.
-/

namespace RailBridge.Paired.Ten
open Finset
noncomputable section

open Uniform

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {z : V → Bool} {C X A B Y : Finset V} {F T : Finset E}

def Direct (g : E → V × V) (C X : Finset V) :=
  X ⊂ C ∧ Major g X ∧ (traceOn g C X).card ≤ 4 ∧
    ∀ Y, X ⊂ Y → Y ⊂ C → 12 ≤ (border g Y).card

theorem direct_parts (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hw : CutBound g) (hm : MatchingCuts g) (hc : Major g C)
    (hn : ∀ A, ¬ Half g C A) :
    ∃ P : Finpartition C, (∀ X ∈ P.parts, X.card = 1 ∨ Direct g C X) ∧
      ∀ A, A ⊂ C → Major g A → ∃ X ∈ P.parts, A ⊆ X := by
  have ht (X) (hx : X ⊂ C) (h : Major g X) : (traceOn g C X).card ≤ 4 := by
    have h₁ : (traceOn g C X).card ≤ 5 := common_le hl hw hm hc h hx
    have := Nat.lt_of_le_of_ne h₁ (fun he => hn X ⟨hx,h,he⟩)
    omega
  have hu (X Y) (hx : X ⊂ C) (hy : Y ⊂ C) (h : Major g X) (h' : Major g Y)
      (hd : ¬ Disjoint X Y) : X ∪ Y ⊂ C ∧ Major g (X ∪ Y) := by
    by_cases hxy : X ⊆ Y
    · rw [union_eq_right.mpr hxy]
      exact ⟨hy,h'⟩
    by_cases hyx : Y ⊆ X
    · rw [union_eq_left.mpr hyx]
      exact ⟨hx,h⟩
    have hs := union_subset hx.1 hy.1
    have ho := hc.2.1.trans (card_le_card (other_subset hs))
    refine ⟨⟨hs,?_⟩,(crossing hl hw hm h h' hd hxy hyx ho).2.1⟩
    intro he
    have heq := Subset.antisymm hs he
    have hd' := trace_union g hx.1 hy.1
    rw [heq,trace_self] at hd'
    have had := card_union_le (traceOn g C X) (traceOn g C Y)
    rw [← hd',hc.2.2] at had
    have := ht X hx h
    have := ht Y hy h'
    omega
  obtain ⟨P,hp,ha,hmax⟩ := child_partition (Major g) ((by decide : 1 < 5).trans_le hc.1)
    (fun _ h => (by decide : 0 < 5).trans_le h.1) hu
  refine ⟨P,?_,ha⟩
  intro X hx
  obtain ⟨hs,h|h⟩ := hp X hx
  · exact .inl h
  refine .inr ⟨hs,h,ht X hs h,?_⟩
  intro Y hxy hy
  have hy₁ := h.1.trans (card_le_card hxy.1)
  have hy₂ := hc.2.1.trans (card_le_card (other_subset hy.1))
  have := ten_lower hw (A := Y) (by omega) (by omega)
  have hn' : (border g Y).card ≠ 10 :=
    fun he => hxy.2 (hmax _ hx Y hy ⟨hy₁,hy₂,he⟩ hxy.1)
  have := paid_counts hg hl Y
  omega

#print axioms direct_parts

end
end RailBridge.Paired.Ten
