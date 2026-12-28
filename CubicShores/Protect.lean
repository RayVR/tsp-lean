import CubicShores.Family
import CubicShores.Ports

/-!
# Protection under composition

At three contacts both smaller graphs carry their own protection
requirements. At four contacts use a smallest prescribed shore.
The two distinct colors on its contacts protect the shore itself.
-/

namespace CubicShores
open Finset

variable {E : Type} [DecidableEq E] {A : Finset E} {p q : E → Finset E}
    {X Y U W : Finset E}

variable {B C : Finset E} {P : Finset E → Finset E → Prop} {c d : E → Fin 3}

private theorem keep (hf : Frame A p q X Y B)
    (hp : Protected B (cap B p X) (cap B q Y) (withinShore A X Y P) c)
    (heq : ∀ e ∈ X ∪ Y, d e = c e) (h₁ : EitherSide A P U W) (hu : Four A p q U W)
    {i : Fin 3} (hi : ∀ e ∈ rim U W, d e = i) : ¬(U ⊆ X ∧ W ⊆ Y) := by
  rintro ⟨hux,hwy⟩
  apply hp ⟨hux,hwy,h₁⟩ (hu.x.lower hux hf.xs) (hu.y.lower hwy hf.ys) hu.cut i
  intro e he
  have hs : e ∈ X ∪ Y := by
    rcases mem_rim.mp he with h|h
    · exact mem_union_left _ (hux h.1)
    exact mem_union_right _ (hwy h.1)
  exact (heq e hs).symm.trans (hi e he)

theorem preserve (h : Cubic A p q) (hf : Frame A p q X Y B) (hg : Frame A p q (A \ X) (A \ Y) C)
    (hc : Tait B (cap B p X) (cap B q Y) c)
    (hd : Tait C (cap C p (A \ X)) (cap C q (A \ Y)) d)
    (hp : Protected B (cap B p X) (cap B q Y) (withinShore A X Y P) c)
    (hr : Protected C (cap C p (A \ X)) (cap C q (A \ Y)) (withinShore A (A \ X) (A \ Y) P) d)
    (heq : ∀ e ∈ rim X Y, c e = d e)
    (hk : width X Y = 3 ∨ (Family A P ∧ EitherSide A P X Y)) :
    ∃ f, Tait A p q f ∧ Protected A p q P f := by
  have ht := glue hf hg hc hd heq
  refine ⟨_,ht,?_⟩
  intro U W hP hu hw hw4 i hi
  have hl := mono_large h hu hw ht hw4 i hi
  have hP' : EitherSide A P U W := Or.inl hP
  have hpo := hP'.opp hu.sub hw.sub
  have ho : ∀ e ∈ rim (A \ U) (A \ W), join X Y c d e = i := by
    rwa [rim_opp hu.sub hw.sub]
  have h₀ : Compatible A X Y U W := by
    rcases hk with h3|⟨hl,hp⟩
    · have hx : 3 < X.card + Y.card := by
        have hs := hg.room
        rwa [sdiff_sdiff_eq_self hf.x.sub,sdiff_sdiff_eq_self hf.y.sub] at hs
      exact Small.compatible ⟨hf.x,hf.y,h3,hx,hf.room⟩ h ht hu hw hw4 hi
    exact hl.both hf.x.sub hf.y.sub hu.sub hw.sub hp hP'
  rcases h₀ with h₀|h₀|h₀|h₀
  · exact keep hf hp (fun _ => join_left _ _) hP' hl hi h₀
  · exact keep hg hr (fun _ => join_right heq) hP' hl hi h₀
  · exact keep hf hp (fun _ => join_left _ _) hpo (hl.opp h) ho h₀
  exact keep hg hr (fun _ => join_right heq) hpo (hl.opp h) ho h₀

def Least (A : Finset E) (p q : E → Finset E) (P : Finset E → Finset E → Prop)
    (X Y : Finset E) : Prop :=
  ∀ ⦃U W⦄, Four A p q U W → EitherSide A P U W → X.card + Y.card ≤ U.card + W.card

theorem smallest (hh : ∃ X Y, Four A p q X Y ∧ EitherSide A P X Y) :
    ∃ X Y, Four A p q X Y ∧ EitherSide A P X Y ∧ Least A p q P X Y := by
  classical
  have h : ∃ n, ∃ X Y, Four A p q X Y ∧ EitherSide A P X Y ∧ X.card + Y.card = n := by
    obtain ⟨X,Y,hf,hp⟩ := hh
    exact ⟨_,X,Y,hf,hp,rfl⟩
  obtain ⟨X,Y,hf,hp,he⟩ := Nat.find_spec h
  refine ⟨X,Y,hf,hp,?_⟩
  intro U W hu hw
  rw [he]
  exact Nat.find_min' h ⟨U,W,hu,hw,rfl⟩

theorem Least.protect (hl : Least A p q P X Y) (h : Cubic A p q) (hs : Four A p q X Y)
    (hf : Frame A p q X Y B) (hc : Tait B (cap B p X) (cap B q Y) c) :
    Protected B (cap B p X) (cap B q Y) (withinShore A X Y P) c := by
  intro U W hP hu hw hw4 i hi
  obtain ⟨hux,hwy,hp⟩ := hP
  have hh : Four A p q U W := by
    have h₁ := card_le_card (sdiff_subset_sdiff (Subset.refl A) hux)
    have h₂ := card_le_card (sdiff_subset_sdiff (Subset.refl A) hwy)
    exact ⟨hf.x.lift hu hux,hf.y.lift hw hwy,hw4,color_four (hf.cubic h) hu hw hc hw4 i hi,
      lt_of_lt_of_le hs.rest (Nat.add_le_add h₁ h₂)⟩
  have hmin := hl hh hp
  have h₁ := card_le_card hux
  have h₂ := card_le_card hwy
  have he := eq_of_subset_of_card_le hux (by omega)
  have he' := eq_of_subset_of_card_le hwy (by omega)
  subst U W
  obtain ⟨a,b,hne,he⟩ := card_eq_two.mp (four_counts h hf.x hf.y hw4).2.1
  have ha : a ∈ Y \ X := by simp [he]
  have hb : b ∈ Y \ X := by simp [he]
  exact hne (hf.contacts hc.1 ha hb ((hi a (mem_union_right _ ha)).trans
    (hi b (mem_union_right _ hb)).symm))

end CubicShores
