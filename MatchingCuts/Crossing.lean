import MatchingCuts.Corners

/-!
# The four corners of two crossing cuts

Add their four boundaries. Each edge in both initial cuts saves
two units. The cut bounds leave no such saving.
-/

namespace RailBridge.Paired.Ten
open Finset
noncomputable section

open Uniform

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {z : V → Bool} {C X A B Y : Finset V} {F T : Finset E}

omit [Fintype V] in
private theorem four_boundaries (g : E → V × V) (A B : Finset V) :
    (border g (A ∩ B)).card + (border g (A ∪ B)).card + (border g (A \ B)).card +
      (border g (B \ A)).card + 2 * (border g A ∩ border g B).card =
      2 * (border g A).card + 2 * (border g B).card := by
  simp only [border,inter_filter,inter_univ,filter_filter,card_filter,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  simp only [mem_union,mem_inter,mem_sdiff]
  by_cases h₁ : (g e).1 ∈ A <;> by_cases h₂ : (g e).2 ∈ A <;>
    by_cases h₃ : (g e).1 ∈ B <;> by_cases h₄ : (g e).2 ∈ B <;> simp [h₁,h₂,h₃,h₄]

theorem crossing (hl : ∀ e, (g e).1 ≠ (g e).2) (hw : CutBound g) (hm : MatchingCuts g)
    (ha : Major g A) (hb : Major g B) (hi : ¬ Disjoint A B)
    (hab : ¬ A ⊆ B) (hba : ¬ B ⊆ A) (ho : 5 ≤ (A ∪ B)ᶜ.card) :
    Major g (A ∩ B) ∧ Major g (A ∪ B) ∧ Major g (A \ B) ∧ Major g (B \ A) ∧
    Disjoint (border g A) (border g B) := by
  obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp hi
  have h₁ := corner_size hl hw hm ha hb ⟨v,mem_inter.mpr ⟨hv,hv'⟩⟩
  have h₂ : 5 ≤ (A ∪ B).card := ha.1.trans (card_le_card subset_union_left)
  have h₃ := gap_size hl hw hm ha hb hab
  have h₄ := gap_size hl hw hm hb ha hba
  have sup (S : Finset V) (hs : S ⊆ A ∪ B) : 5 ≤ Sᶜ.card :=
    ho.trans (card_le_card (other_subset hs))
  have h₁' := sup (A ∩ B) (inter_subset_left.trans subset_union_left)
  have h₃' := sup (A \ B) (sdiff_subset.trans subset_union_left)
  have h₄' := sup (B \ A) (sdiff_subset.trans subset_union_right)
  have ht (S : Finset V) (hs : 5 ≤ S.card) (hs' : 5 ≤ Sᶜ.card) :
      10 ≤ (border g S).card := ten_lower hw (by omega) (by omega)
  have := ht _ h₁ h₁'
  have := ht _ h₂ ho
  have := ht _ h₃ h₃'
  have := ht _ h₄ h₄'
  have h := four_boundaries g A B
  rw [ha.2.2,hb.2.2] at h
  exact ⟨⟨h₁,h₁',by omega⟩,⟨h₂,ho,by omega⟩,⟨h₃,h₃',by omega⟩,⟨h₄,h₄',by omega⟩,
    disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))⟩

/-- The portion of the outer cut with its inner end in a subshore. -/
def traceOn (g : E → V × V) (C A : Finset V) := border g A ∩ border g C

omit [Fintype V] in
theorem trace_mono (g : E → V × V) (ha : A ⊆ B) (hb : B ⊆ C) :
    traceOn g C A ⊆ traceOn g C B := by
  intro e h
  obtain ⟨h,hc⟩ := mem_inter.mp h
  refine mem_inter.mpr ⟨?_,hc⟩
  have h₁ : (g e).1 ∈ A → (g e).1 ∈ B := fun h => ha h
  have h₂ : (g e).2 ∈ A → (g e).2 ∈ B := fun h => ha h
  have h₃ : (g e).1 ∈ B → (g e).1 ∈ C := fun h => hb h
  have h₄ : (g e).2 ∈ B → (g e).2 ∈ C := fun h => hb h
  rw [mem_border] at hc h ⊢
  tauto

omit [Fintype V] in
theorem trace_union (g : E → V × V) (ha : A ⊆ C) (hb : B ⊆ C) :
    traceOn g C (A ∪ B) = traceOn g C A ∪ traceOn g C B := by
  apply Subset.antisymm
  · intro e h
    simp only [traceOn,mem_inter,mem_border,mem_union] at h ⊢
    tauto
  exact union_subset (trace_mono g subset_union_left (union_subset ha hb))
    (trace_mono g subset_union_right (union_subset ha hb))

omit [Fintype V] in
theorem trace_diff (g : E → V × V) (hs : A ⊆ C) :
    traceOn g C (C \ A) = border g C \ traceOn g C A := by
  ext e
  have h₁ : (g e).1 ∈ A → (g e).1 ∈ C := fun h => hs h
  have h₂ : (g e).2 ∈ A → (g e).2 ∈ C := fun h => hs h
  simp only [traceOn,mem_inter,mem_sdiff,mem_border]
  tauto

omit [Fintype V] in
theorem trace_disjoint (g : E → V × V) (ha : A ⊆ C) (hb : B ⊆ C) (hd : Disjoint A B) :
    Disjoint (traceOn g C A) (traceOn g C B) := by
  have h : B ⊆ C \ A := fun _ h => mem_sdiff.mpr ⟨hb h,disjoint_left.mp hd.symm h⟩
  have hh := trace_mono g h sdiff_subset
  rw [trace_diff g ha] at hh
  exact disjoint_left.mpr fun _ he he' => (mem_sdiff.mp (hh he')).2 he

#print axioms crossing

end
end RailBridge.Paired.Ten
