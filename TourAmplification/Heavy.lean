import SupportRank
import SubtourVertex
import VertexDirection
import TightSpan

/-!
# A heavy edge at each extreme point

Choose a smallest nonsingleton member of a laminar spanning family.
Its degree equations determine the internal support. Consequently its
average positive edge has mass at least two thirds.
-/

namespace TourAmplification

open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [LinearOrder V] {x : V → V → ℝ}

private theorem inner_sum (hx : SubtourFeasible x) (U : Finset V) :
    crossWeight x U U = 2 * ∑ e ∈ innerEdges x U, x e.1 e.2 := by
  let f (i j : V) := if i < j ∧ 0 < x i j then x i j else 0
  have heq : ∑ e ∈ innerEdges x U, x e.1 e.2 = ∑ i ∈ U, ∑ j ∈ U, f i j := by
    have he : innerEdges x U =
        (U ×ˢ U).filter fun e => e.1 < e.2 ∧ 0 < x e.1 e.2 := by
      ext e
      simp [innerEdges,and_assoc]
    rw [he,sum_filter,sum_product]
  have hf (i j) : x i j = f i j + f j i := by
    rcases lt_trichotomy i j with h|h|h
    · rcases (hx.nonneg i j).eq_or_lt with hz|hp
      · simp [f,hx.symm j i,← hz]
      simp [f,h,hp,not_lt.mpr h.le]
    · subst j
      simp [f,hx.diag_zero]
    rcases (hx.nonneg j i).eq_or_lt with hz|hp
    · simp [f,hx.symm i j,← hz]
    simp [f,hx.symm i j,h,hp,not_lt.mpr h.le]
  rw [heq,two_mul]
  unfold crossWeight
  simp_rw [hf,sum_add_distrib]
  exact congrArg _ (sum_comm (f := fun i j => f j i))

private theorem leaf (hn : 3 ≤ Fintype.card V) (L : Finset (Finset V))
    (ht : ∀ U ∈ L, IsTightCut x U)
    (hl : ∀ S ∈ L, ∀ T ∈ L, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S) :
    ∃ U : Finset V, 2 ≤ U.card ∧ cutWeight x U ≤ 2 ∧
      (((L.image fun S => S ∩ U).erase ∅).erase U).card ≤ U.card := by
  let F := (insert univ L).filter fun S => 2 ≤ S.card
  have hex : F.Nonempty := ⟨univ,mem_filter.mpr ⟨mem_insert_self _ _,by simpa using
    (show 2 ≤ Fintype.card V by omega)⟩⟩
  obtain ⟨U, hu, hm⟩ := exists_min_image F card hex
  obtain ⟨hU, hc⟩ := mem_filter.mp hu
  refine ⟨U,hc,?_,?_⟩
  · rcases mem_insert.mp hU with h|h
    · simp [h,cutWeight,crossWeight]
    exact (ht _ h).2.2.le
  have hsub : ((L.image fun S => S ∩ U).erase ∅).erase U ⊆ U.image (fun i => ({i} : Finset V)) := by
    intro A hA
    obtain ⟨ha,hb⟩ := mem_erase.mp hA
    obtain ⟨he,hc'⟩ := mem_erase.mp hb
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hc'
    have hsu : S ⊆ U := by
      rcases mem_insert.mp hU with h|h
      · exact h.symm ▸ subset_univ _
      rcases hl S hs U h with hd|hsu|hus
      · exact False.elim (he (disjoint_iff_inter_eq_empty.mp hd))
      · exact hsu
      exact False.elim (ha (inter_eq_right.mpr hus))
    rw [inter_eq_left.mpr hsu] at he ha ⊢
    have hone : S.card = 1 := by
      have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
      by_contra h
      exact (not_le_of_gt (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsu,ha⟩)))
        (hm S (mem_filter.mpr ⟨mem_insert_of_mem hs,by omega⟩))
    obtain ⟨i, rfl⟩ := card_eq_one.mp hone
    exact mem_image.mpr ⟨i,hsu (mem_singleton_self _),rfl⟩
  exact (card_le_card hsub).trans card_image_le

private theorem heavy_ordered (hn : 3 ≤ Fintype.card V) (hx : SubtourFeasible x)
    (hm : ∀ a b : V → V → ℝ, SubtourFeasible a → SubtourFeasible b →
      (∀ u v, a u v + b u v = 2 * x u v) → a = b) :
    ∃ i j, i ≠ j ∧ 2/3 ≤ x i j := by
  obtain ⟨L,ht,hl,hspan⟩ := exists_laminar_tight_span hx
  obtain ⟨U,hu,hc,hr⟩ := leaf hn L ht hl
  have hdeg := cutWeight_eq_two_mul_card_sub hx.row_sum U
  by_cases h2 : U.card = 2
  · obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp h2
    refine ⟨i,j,hij,?_⟩
    simp [crossWeight,hij,hx.diag_zero,hx.symm j i] at hdeg
    linarith
  have h3 : (3 : ℝ) ≤ U.card := by exact_mod_cast (show 3 ≤ U.card by omega)
  have hbound := (innerEdges_card_le_traces hx L (fun y hs hz hy =>
    direction_zero hx hm y hs hz (hspan y hs hz hy)) U).trans hr
  rw [inner_sum hx U] at hdeg
  have hne : (innerEdges x U).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at hdeg
    linarith
  by_contra! h
  have hsum : (∑ e ∈ innerEdges x U, x e.1 e.2) < ∑ _e ∈ innerEdges x U, (2/3 : ℝ) :=
    sum_lt_sum_of_nonempty hne fun e he =>
      h _ _ (ne_of_lt (mem_filter.mp he).2.2.2.1)
  rw [sum_const,nsmul_eq_mul] at hsum
  have : ((innerEdges x U).card : ℝ) ≤ U.card := by exact_mod_cast hbound
  linarith

/-- Every vertex of the subtour polytope has an edge of mass at least two thirds. -/
theorem heavy {W : Type} [DecidableEq W] [Fintype W] {y : W → W → ℝ}
    (hn : 3 ≤ Fintype.card W) (hy : SubtourFeasible y)
    (hm : ∀ a b : W → W → ℝ, SubtourFeasible a → SubtourFeasible b →
      (∀ u v, a u v + b u v = 2 * y u v) → a = b) :
    ∃ i j, i ≠ j ∧ 2/3 ≤ y i j := by
  let old : DecidableEq W := inferInstance
  let e := Fintype.equivFin W
  let ord : LinearOrder W := LinearOrder.lift' e e.injective
  letI : LinearOrder W := ord
  have he : old = ord.toDecidableEq := Subsingleton.elim _ _
  apply heavy_ordered hn
  · rw [← he]
    exact hy
  rw [← he]
  exact hm

#print axioms heavy

end
end TourAmplification
