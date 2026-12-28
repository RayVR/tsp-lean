import CubicShores.Glue

/-!
# A family of prescribed cuts

A request applies to both orientations of a cut. Keep just the
orientations inside the chosen shore in a smaller graph.
-/

namespace CubicShores
open Finset

variable {E : Type} [DecidableEq E] {A : Finset E} {p q : E → Finset E}
    {X Y U W : Finset E}

variable {B : Finset E} {P : Finset E → Finset E → Prop}

theorem Compatible.opp (hk : Compatible A X Y U W) (hx : X ⊆ A) (hy : Y ⊆ A) :
    Compatible A (A \ X) (A \ Y) U W := by
  unfold Compatible at *
  rw [sdiff_sdiff_eq_self hx,sdiff_sdiff_eq_self hy]
  tauto

theorem Compatible.other (hk : Compatible A X Y U W) (hu : U ⊆ A) (hw : W ⊆ A) :
    Compatible A X Y (A \ U) (A \ W) := by
  unfold Compatible at *
  rw [sdiff_sdiff_eq_self hu,sdiff_sdiff_eq_self hw]
  tauto

theorem Compatible.down (hk : Compatible A X Y U W) (hs : B ⊆ A)
    (hu : U ⊆ B) (hw : W ⊆ B) : Compatible B X Y U W := by
  have down {S T : Finset E} (ht : T ⊆ B) (hf : T ⊆ A \ S) : T ⊆ B \ S :=
    fun _ he => mem_sdiff.mpr ⟨ht he,(mem_sdiff.mp (hf he)).2⟩
  have low {S : Finset E} : B \ S ⊆ A \ S := sdiff_subset_sdiff hs (Subset.refl _)
  rcases hk with h|h|h|h
  · exact .inl h
  · exact .inr (.inl ⟨down hu h.1,down hw h.2⟩)
  · exact .inr (.inr (.inl ⟨low.trans h.1,low.trans h.2⟩))
  exact .inr (.inr (.inr ⟨down sdiff_subset (low.trans h.1),down sdiff_subset (low.trans h.2)⟩))

def Family (A : Finset E) (P : Finset E → Finset E → Prop) : Prop :=
  ∀ ⦃X Y U W⦄, P X Y → P U W → Compatible A X Y U W

def EitherSide (A : Finset E) (P : Finset E → Finset E → Prop) (X Y : Finset E) : Prop :=
  P X Y ∨ P (A \ X) (A \ Y)

def withinShore (A X Y : Finset E) (P : Finset E → Finset E → Prop) (U W : Finset E) : Prop :=
  U ⊆ X ∧ W ⊆ Y ∧ EitherSide A P U W

theorem Family.both (hl : Family A P)
    (hx : X ⊆ A) (hy : Y ⊆ A) (hu : U ⊆ A) (hw : W ⊆ A)
    (h₁ : EitherSide A P X Y) (h₂ : EitherSide A P U W) : Compatible A X Y U W := by
  have opp (U W : Finset E) (h : Compatible A (A \ X) (A \ Y) U W) : Compatible A X Y U W := by
    have k := h.opp sdiff_subset sdiff_subset
    rwa [sdiff_sdiff_eq_self hx,sdiff_sdiff_eq_self hy] at k
  have other (h : Compatible A X Y (A \ U) (A \ W)) : Compatible A X Y U W := by
    have k := h.other sdiff_subset sdiff_subset
    rwa [sdiff_sdiff_eq_self hu,sdiff_sdiff_eq_self hw] at k
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
  · exact hl h₁ h₂
  · exact other (hl h₁ h₂)
  · exact opp _ _ (hl h₁ h₂)
  exact other (opp _ _ (hl h₁ h₂))

theorem Family.down (hl : Family A P) (hf : Frame A p q X Y B) :
    Family B (withinShore A X Y P) := by
  intro S T U W h₁ h₂
  exact (hl.both (h₁.1.trans hf.x.sub) (h₁.2.1.trans hf.y.sub) (h₂.1.trans hf.x.sub)
    (h₂.2.1.trans hf.y.sub) h₁.2.2 h₂.2.2).down hf.sub
      (h₂.1.trans hf.xs) (h₂.2.1.trans hf.ys)

theorem EitherSide.opp (hp : EitherSide A P X Y) (hx : X ⊆ A) (hy : Y ⊆ A) :
    EitherSide A P (A \ X) (A \ Y) := by
  unfold EitherSide
  rw [sdiff_sdiff_eq_self hx,sdiff_sdiff_eq_self hy]
  exact Or.symm hp

/-- Every requested cut of size four has more than one color. -/
def Protected (A : Finset E) (p q : E → Finset E) (P : Finset E → Finset E → Prop)
    (c : E → Fin 3) : Prop :=
  ∀ ⦃U W⦄, P U W → Side A p U → Side A q W → width U W = 4 →
    ∀ i, ¬∀ e ∈ rim U W, c e = i

theorem Protected.permute {c : E → Fin 3} (hp : Protected A p q P c) (g : Equiv.Perm (Fin 3)) :
    Protected A p q P (g ∘ c) := by
  intro U W hu hx hy hw i hi
  exact hp hu hx hy hw (g.symm i) fun e he =>
    (Equiv.apply_eq_iff_eq_symm_apply g).mp (hi e he)

end CubicShores
