import ManyPairs.Split

/-!
# The stars at each half of a split vertex
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E J : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype J] [DecidableEq J] {g : E → V × V}

omit [Fintype V] [Fintype E] [DecidableEq J] in
private theorem splitVertex_eq_center_iff (v : J → V) (M : J → Finset E)
    (hv : Function.Injective v) (e : E) (u : V) (j : J) :
    manySplitVertex v M e u = .inl (v j) ↔ u = v j ∧ e ∉ M j := by
  have hd : ∀ i k, i ≠ k → v i = v k → Disjoint (M i) (M k) := by
    intro i k hik heq
    exact (hik (hv heq)).elim
  constructor
  · intro heq
    have hu := manyCollapse_splitVertex v M e u
    rw [heq] at hu
    change v j = u at hu
    rw [eq_comm] at hu
    refine ⟨hu,?_⟩
    intro hem
    have hi := (manySplitVertex_eq_inr_iff v M hd e u j).mpr ⟨hu.symm,hem⟩
    rw [heq] at hi
    exact Sum.inl_ne_inr hi
  · rintro ⟨rfl,hem⟩
    cases heq : manySplitVertex v M e (v j) with
    | inl x =>
        have hx := manyCollapse_splitVertex v M e (v j)
        rw [heq] at hx
        change x = v j at hx
        exact congrArg Sum.inl hx
    | inr k =>
        have hk := (manySplitVertex_eq_inr_iff v M hd e (v j) k).mp heq
        have hkj : k = j := hv hk.1
        exact (hem (hkj ▸ hk.2)).elim

omit [Fintype V] [Fintype E] [DecidableEq J] in
private theorem splitVertex_eq_unmarked_iff (v : J → V) (M : J → Finset E)
    (e : E) (u x : V) (hx : ∀ j, v j ≠ x) :
    manySplitVertex v M e u = .inl x ↔ u = x := by
  constructor
  · intro heq
    have hu := manyCollapse_splitVertex v M e u
    rw [heq] at hu
    simpa only [manyCollapse] using hu.symm
  · intro hux
    subst u
    cases heq : manySplitVertex v M e x with
    | inl y =>
        have hy := manyCollapse_splitVertex v M e x
        rw [heq] at hy
        change y = x at hy
        exact congrArg Sum.inl hy
    | inr j =>
        have hj := manyCollapse_splitVertex v M e x
        rw [heq] at hj
        change v j = x at hj
        exact (hx j hj).elim

omit [Fintype V] in
theorem manySplit_mark_star
    (hl : ∀ e, (g e).1 ≠ (g e).2) (v : J → V) (M : J → Finset E)
    (hm : ∀ j, M j ⊆ star g (v j) ∧ (M j).card = 2)
    (hv : Function.Injective v) (j : J) :
    star (manySplit g v M) (.inr j) = insert (.inr j) ((M j).image Sum.inl) := by
  have hd : ∀ i k, i ≠ k → v i = v k → Disjoint (M i) (M k) := by
    intro i k hik heq
    exact (hik (hv heq)).elim
  ext z
  rw [CycleMidpoint.star_iff (manySplit_loopless hl v M)]
  rcases z with e | k
  · simp only [manySplit,manySplitVertex_eq_inr_iff v M hd,mem_insert,
      Sum.inl.injEq,Sum.inl_ne_inr,false_or,mem_image]
    constructor
    · rintro (⟨_,he⟩ | ⟨_,he⟩)
      · exact ⟨e,he,rfl⟩
      · exact ⟨e,he,rfl⟩
    · rintro ⟨_,he,rfl⟩
      rcases (CycleMidpoint.star_iff hl).mp ((hm j).1 he) with h | h
      · exact .inl ⟨h.symm,he⟩
      · exact .inr ⟨h.symm,he⟩
  · simp [manySplit]

omit [Fintype V] in
theorem manySplit_other_star
    (hl : ∀ e, (g e).1 ≠ (g e).2) (v : J → V) (M : J → Finset E)
    (hv : Function.Injective v) (j : J) :
    star (manySplit g v M) (.inl (v j)) =
      insert (.inr j) (((star g (v j)) \ M j).image Sum.inl) := by
  ext z
  rw [CycleMidpoint.star_iff (manySplit_loopless hl v M)]
  rcases z with e | k
  · simp only [manySplit,splitVertex_eq_center_iff v M hv,mem_insert,
      Sum.inl.injEq,Sum.inl_ne_inr,false_or,mem_image,mem_sdiff,exists_eq_right]
    rw [CycleMidpoint.star_iff hl]
    tauto
  · simp only [manySplit,Sum.inl.injEq,Sum.inr.injEq,Sum.inr_ne_inl,
      false_or,mem_insert,mem_image,Sum.inr.injEq,Sum.inl_ne_inr,
      and_false,exists_false,or_false]
    exact ⟨fun h => hv h,fun h => congrArg v h⟩

omit [Fintype V] in
theorem manySplit_full_star
    (hl : ∀ e, (g e).1 ≠ (g e).2) (v : J → V) (M : J → Finset E)
    (x : V) (hx : ∀ j, v j ≠ x) :
    star (manySplit g v M) (.inl x) = (star g x).image Sum.inl := by
  ext z
  rw [CycleMidpoint.star_iff (manySplit_loopless hl v M)]
  rcases z with e | j
  · simp only [manySplit,splitVertex_eq_unmarked_iff v M e _ x hx,mem_image,
      Sum.inl.injEq,exists_eq_right]
    rw [CycleMidpoint.star_iff hl]
  · simp [manySplit,hx]

#print axioms manySplit_mark_star
#print axioms manySplit_other_star
#print axioms manySplit_full_star

end
end RailBridge.Paired
