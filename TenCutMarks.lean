import TenCutSizes

/-!
# Marks on minimum shores of a factor

A ten-edge cut missed by one color is a minimum cut after contraction
of that color. The minimal shores are disjoint. One vertex on each of
them pays for the full deficit at every missed ten-edge cut.
-/

namespace RailBridge.Paired.Ten
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {z : V → Bool} {A : Finset E}

/-- A balanced shore with a ten-edge matching as its boundary. -/
def MatchingShore (g : E → V × V) (z : V → Bool) (X : Finset V) : Prop :=
  ∃ f : V → Bool, side f true = X ∧ boundary g f = 10 ∧
    (∀ v, (pins g v f).card ≤ 1) ∧ X.card = 2 * (X.filter fun v => z v = true).card

omit [DecidableEq E] [DecidableEq V] [Fintype V] in
private theorem cut_difference (g : E → V × V) (f h : V → Bool) :
    boundary g (fun v => f v && !h v) + boundary g (fun v => h v && !f v) ≤
      boundary g f + boundary g h := by
  unfold boundary
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro e _
  dsimp only
  cases f (g e).1 <;> cases h (g e).1 <;> cases f (g e).2 <;> cases h (g e).2 <;> decide

private def Misses (g : E → V × V) (A : Finset E) (f : V → Bool) :=
  PathSubtour.Nonconstant f ∧ ∀ e ∈ A, f (g e).1 = f (g e).2

private def MinimumSide (g : E → V × V) (A : Finset E) (X : Finset V) :=
  ∃ f, side f true = X ∧ Misses g A f ∧ boundary g f = 10

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
private theorem difference_not_constant {f h : V → Bool}
    (hf : Misses g A f) (hh : Misses g A h) (hne : ¬ side f true ⊆ side h true) :
    Misses g A (fun v => f v && !h v) := by
  constructor
  · obtain ⟨i,hi,hni⟩ := not_subset.mp hne
    simp [side] at hi hni
    obtain ⟨u,v,huv⟩ := hf.1
    have he : ∃ j, f j = false := by
      by_contra! h
      exact huv (by simp [Bool.eq_true_of_not_eq_false (h u), Bool.eq_true_of_not_eq_false (h v)])
    obtain ⟨j,hj⟩ := he
    exact ⟨i,j,by simp [hi,hni,hj]⟩
  · intro e he
    simp only [hf.2 e he,hh.2 e he]

omit [DecidableEq E] in
private theorem uncross (hmin : ∀ f, Misses g A f → 10 ≤ boundary g f)
    {X Y : Finset V} (hx : MinimumSide g A X) (hy : MinimumSide g A Y)
    (h₁ : ¬ X ⊆ Y) (h₂ : ¬ Y ⊆ X) :
    MinimumSide g A (X \ Y) := by
  obtain ⟨f,rfl,hf,hfc⟩ := hx
  obtain ⟨h,rfl,hh,hhc⟩ := hy
  have hf' := difference_not_constant hf hh h₁
  have hh' := difference_not_constant hh hf h₂
  refine ⟨_,?_,hf',?_⟩
  · ext v
    simp [side]
  have := hmin _ hf'
  have := hmin _ hh'
  have := cut_difference g f h
  omega

/-- Count disjoint balanced shores with a matching boundary. -/
def FewMatchingShores (g : E → V × V) (z : V → Bool) : Prop :=
  ∀ D : Finset (Finset V), (∀ X ∈ D, MatchingShore g z X) →
    (∀ X ∈ D, ∀ Y ∈ D, X ≠ Y → Disjoint X Y) → D.card ≤ 6

/-- A missed ten-edge cut has a mark on each side. -/
theorem marks (hg : Quartic g) (hw : CutBound g) (hz : ∀ e, z (g e).1 ≠ z (g e).2)
    (ha : ∀ v, (A ∩ star g v).card = 2)
    (hpair : ∀ f : V → Bool, (∀ a, 8 ≤ (side f a).card) → boundary g f ≤ 10 →
      (∀ e ∈ A, f (g e).1 = f (g e).2) → ∀ v, (pins g v f).card ≠ 2)
    (hcount : FewMatchingShores g z) :
    ∃ M : Finset V, M.card ≤ 6 ∧ ∀ f : V → Bool, PathSubtour.Nonconstant f →
      (∀ e ∈ A, f (g e).1 = f (g e).2) → boundary g f = 10 →
      ∃ v ∈ side f true, v ∈ M := by
  classical
  have hmin (f) (hf : Misses g A f) : 10 ≤ boundary g f := by
    by_contra! h
    have := (missed_size hz hg hw ha hf.2 hf.1 (by omega)).1
    omega
  let C := univ.filter (MinimumSide g A)
  let D := C.filter fun X => ∀ Y ∈ C, Y ⊆ X → X ⊆ Y
  have hC (X) : X ∈ C ↔ MinimumSide g A X := by simp [C]
  have below (X) (hx : X ∈ C) : ∃ Y ∈ D, Y ⊆ X := by
    obtain ⟨Y,hy,hsmall⟩ := exists_min_image (C.filter fun Y => Y ⊆ X) Finset.card
      ⟨X,mem_filter.mpr ⟨hx,Subset.rfl⟩⟩
    obtain ⟨hy,hyx⟩ := mem_filter.mp hy
    refine ⟨Y,mem_filter.mpr ⟨hy,?_⟩,hyx⟩
    intro Z hz' hzy
    have := hsmall Z (mem_filter.mpr ⟨hz',hzy.trans hyx⟩)
    rw [eq_of_subset_of_card_le hzy this]
  have hd : ∀ X ∈ D, ∀ Y ∈ D, X ≠ Y → Disjoint X Y := by
    intro X hx Y hy hxy
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    have h₁ : ¬ X ⊆ Y := fun h => hxy (Subset.antisymm h (hy' X hx h))
    have h₂ : ¬ Y ⊆ X := fun h => hxy (Subset.antisymm (hx' Y hy h) h)
    have hu := uncross hmin ((hC _).mp hx) ((hC _).mp hy) h₁ h₂
    exact disjoint_left.mpr fun _ hv => (mem_sdiff.mp
      (hx' _ ((hC _).mpr hu) sdiff_subset hv)).2
  have hshape : ∀ X ∈ D, MatchingShore g z X ∧ X.Nonempty := by
    intro X hx
    obtain ⟨f,rfl,hf,hb⟩ := (hC _).mp (mem_filter.mp hx).1
    have hsize := (missed_size hz hg hw ha hf.2 hf.1 (by omega)).2
    refine ⟨⟨f,rfl,hb,?_,(half_side hz ha hf.2 true).2⟩,
      card_pos.mp (lt_of_lt_of_le (by decide : 0 < 8) (hsize true))⟩
    intro v
    have := hpair f hsize hb.le hf.2 v
    have := pins_two hg ha hf.2 v
    omega
  have hD := hcount D (fun X hx => (hshape X hx).1) hd
  choose v hv using fun X : ↥D => (hshape X.1 X.2).2
  refine ⟨D.attach.image v,card_image_le.trans (by simpa using hD),?_⟩
  intro f hf ht hb
  obtain ⟨X,hx,hsub⟩ := below _ ((hC _).mpr ⟨f,rfl,⟨hf,ht⟩,hb⟩)
  exact ⟨_,hsub (hv ⟨X,hx⟩),mem_image_of_mem v (mem_attach _ _)⟩

#print axioms marks

end
end RailBridge.Paired.Ten
