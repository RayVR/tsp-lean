import SpliceClosure
import RelabelPoint
import ValidClosure

/-!
# Additive gaps between half cuts and cuts with a different denominator

The splice preserves lower bounds that hold for all expansions.
The fractional cost and the tour cost are additive.
-/

namespace HalfCuts
open FractionalCuts TSPRealTours SelectedCutTours CutObjectives

/-- A half-feasible cost p and a tour cost q with a certificate on each expansion. -/
structure SpliceBounds {V : Type} [Fintype V] [DecidableEq V]
    (k : ℕ) (c : V → V → ℝ) (p q : ℝ) : Prop where
  diag : ∀ a, c a a = 0
  symm : ∀ a b, c a b = c b a
  point : ∃ x, Feasible x ∧ objective c x = p
  tour : ∃ r l, IsTour r l ∧ pathCost c r l r = q
  lower : ∀ {W : Type} [Fintype W] [DecidableEq W] (f : W → V), Function.Surjective f →
    ∀ {z : W → W → ℝ}, SubtourFeasible z → Denominator k z →
      q ≤ objective (fun a b => c (f a) (f b)) z

namespace SpliceBounds
variable {V A B : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] {k : ℕ} {p q s t : ℝ}

theorem relabel {c : V → V → ℝ} (h : SpliceBounds k c p q) (e : A ≃ V) :
    SpliceBounds k (fun a b => c (e a) (e b)) p q := by
  obtain ⟨x,hx,hp⟩ := h.point
  obtain ⟨r,hr⟩ := h.tour
  refine ⟨fun _ => h.diag _,fun _ _ => h.symm _ _,
    ⟨_,feasible_relabel e hx,(objective_relabel e c x).trans hp⟩,
    ⟨_,tour_relabel e c r _ hr⟩,?_⟩
  intro W _ _ f hf z hz hd
  exact h.lower (e ∘ f) (e.surjective.comp hf) hz hd

theorem through {c : V → V → ℝ} (h : SpliceBounds k c p q) (a : V) :
    ∃ l, IsTour a l ∧ pathCost c a l a = q := by
  obtain ⟨r,l,hl,hq⟩ := h.tour
  rcases hl.2.2 a with ha|ha
  · subst a
    exact ⟨l,hl,hq⟩
  obtain ⟨u,v,rfl⟩ := List.append_of_mem ha
  exact ⟨_,rotate_isTour _ _ _ _ hl,(rotate_cost c r a u v).symm.trans hq⟩

theorem splice {c : Option A → Option A → ℝ} {d : Option B → Option B → ℝ}
    (h : SpliceBounds k c p q) (g : SpliceBounds k d s t)
    (hn : 3 ≤ Fintype.card (Option A)) (hm : 3 ≤ Fintype.card (Option B)) :
    SpliceBounds k (spliceCost c d) (p + s) (q + t) := by
  obtain ⟨x,hx,hp⟩ := h.point
  obtain ⟨y,hy,hs⟩ := g.point
  obtain ⟨l,hl,hq⟩ := h.through none
  obtain ⟨r,hr,ht⟩ := g.through none
  have hz := hx.splice hy hn hm
  simp only [Fintype.card_option] at hn hm
  haveI : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  haveI : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨b⟩ := ‹Nonempty B›
  obtain ⟨u,w,hw,he⟩ := splice_tour c d h.diag g.diag l r hl hr
  refine ⟨fun v => by simp [spliceCost,h.diag,g.diag],
    fun v w => congrArg₂ (· + ·) (h.symm _ _) (g.symm _ _),
    ⟨_,hz,?_⟩,⟨u,w,hw,by rw [he,hq,ht]⟩,?_⟩
  · rw [splice_cost_value hx.1 hy.1 c d h.symm g.symm h.diag g.diag,hp,hs]
  intro W _ _ f hf z hfe hd
  have hl : Function.Surjective (leftMap (A := A) (B := B)) := by
    rintro (_|i)
    · exact ⟨.inr b,rfl⟩
    · exact ⟨.inl i,rfl⟩
  have hr : Function.Surjective (rightMap (A := A) (B := B)) := by
    rintro (_|j)
    · exact ⟨.inl a,rfl⟩
    · exact ⟨.inr j,rfl⟩
  unfold spliceCost
  rw [objective_add]
  exact add_le_add (h.lower _ (hl.comp hf) hfe hd) (g.lower _ (hr.comp hf) hfe hd)

theorem exact_values {c : V → V → ℝ} (h : SpliceBounds k c p q) (hk : 0 < k)
    (hn : 3 ≤ Fintype.card V) :
    IsLeast {s : ℝ | ∃ x, SubtourFeasible x ∧ Denominator k x ∧ objective c x = s} q ∧
    IsLeast {s : ℝ | ∃ x, FirstClosure x ∧ objective c x = s} q ∧
    IsLeast {s : ℝ | ∃ r l, IsTour r l ∧ pathCost c r l r = s} q := by
  obtain ⟨r,l,ht,hq⟩ := h.tour
  obtain ⟨x,hx,hc⟩ := tour_closure hn ht
  have he := (hc c h.symm).trans hq
  have bound {z : V → V → ℝ} (hz : SubtourFeasible z) (hd : Denominator k z) :
      q ≤ objective c z := h.lower id Function.surjective_id hz hd
  refine ⟨⟨⟨x,hx.1,hx.denominator hk,he⟩,?_⟩,⟨⟨x,hx,he⟩,?_⟩,⟨_,_,ht,hq⟩,?_⟩
  · rintro _ ⟨z,hz,hd,rfl⟩
    exact bound hz hd
  · rintro _ ⟨z,hz,rfl⟩
    exact bound hz.1 (hz.denominator hk)
  · rintro _ ⟨u,w,hw,rfl⟩
    obtain ⟨z,hz,ht'⟩ := tour_closure hn hw
    rw [← ht' c h.symm]
    exact bound hz.1 (hz.denominator hk)

#print axioms splice
#print axioms exact_values
end SpliceBounds
end HalfCuts
