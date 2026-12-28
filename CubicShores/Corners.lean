import CubicShores.Balance

/-!
# Three exits prevent a crossing monochromatic cut

If both sides of a cut of size three split, each side must have at
least three internal edges of the second cut. A cut of size four
cannot supply them.
-/

namespace CubicShores
open Finset

variable {E : Type} [DecidableEq E] {A : Finset E} {p q : E → Finset E}
    {X Y U W : Finset E}

variable {c : E → Fin 3}

def Compatible (A X Y U W : Finset E) : Prop :=
  (U ⊆ X ∧ W ⊆ Y) ∨ (U ⊆ A \ X ∧ W ⊆ A \ Y) ∨
  (A \ U ⊆ X ∧ A \ W ⊆ Y) ∨ (A \ U ⊆ A \ X ∧ A \ W ⊆ A \ Y)

private theorem relation (X Y U W : Finset E) :
    width (X ∩ U) (Y ∩ W) + width (X \ U) (Y \ W) =
    width X Y + 2 * ((X ∩ Y) ∩ rim U W).card := by
  have hx := width_eq (X ∩ U) (Y ∩ W)
  have hy := width_eq (X \ U) (Y \ W)
  have hc := width_eq X Y
  have h₁ := card_sdiff_add_card_inter X U
  have h₂ := card_sdiff_add_card_inter Y W
  have h₃ := card_sdiff_add_card_inter (X ∩ Y) (rim U W)
  have he : (X ∩ Y) \ rim U W =
      ((X ∩ U) ∩ (Y ∩ W)) ∪ ((X \ U) ∩ (Y \ W)) := by
    ext e
    simp only [mem_sdiff,mem_rim,mem_union,mem_inter]
    tauto
  rw [he,card_union_of_disjoint (by
    exact disjoint_left.mpr fun e hu ht =>
      (mem_sdiff.mp (mem_inter.mp ht).1).2 (mem_inter.mp (mem_inter.mp hu).1).2)] at h₃
  omega

private theorem proper_corner (hx : X ⊆ A) (hy : Y ⊆ A) (hu : U ⊆ A) (hw : W ⊆ A)
    (hp : Proper A X Y) (hn : ¬(U ⊆ A \ X ∧ W ⊆ A \ Y)) :
    Proper A (X ∩ U) (Y ∩ W) := by
  constructor
  · by_contra hh
    rw [not_or] at hh
    exact hn ⟨fun e he => mem_sdiff.mpr ⟨hu he,fun hl => hh.1 ⟨e,mem_inter.mpr ⟨hl,he⟩⟩⟩,
      fun e he => mem_sdiff.mpr ⟨hw he,fun hr => hh.2 ⟨e,mem_inter.mpr ⟨hr,he⟩⟩⟩⟩
  exact hp.2.imp (fun h eq => h (Subset.antisymm hx (eq ▸ inter_subset_left : A ⊆ X)))
    (fun h eq => h (Subset.antisymm hy (eq ▸ inter_subset_left : A ⊆ Y)))

private theorem corner_lb (h : Cubic A p q) (hx : Side A p X) (hy : Side A q Y)
    (hk : width X Y = 3) (hc : Tait A p q c)
    (hu : Side A p U) (hw : Side A q W)
    {i : Fin 3} (hi : ∀ e ∈ rim U W, c e = i)
    (hn : ¬(U ⊆ A \ X ∧ W ⊆ A \ Y)) (hn' : ¬(A \ U ⊆ A \ X ∧ A \ W ⊆ A \ Y)) :
    3 ≤ ((X ∩ Y) ∩ rim U W).card := by
  have hp : Proper A X Y := Proper.of_width (by omega)
  have ha := h.cut (hx.inter hu) (hy.inter hw) (proper_corner hx.sub hy.sub hu.sub hw.sub hp hn)
  have hpo := proper_corner hx.sub hy.sub (hu.compl h.left).sub (hw.compl h.right).sub hp hn'
  have he {S T : Finset E} (hs : S ⊆ A) : S ∩ (A \ T) = S \ T := by
    ext e
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun a => ⟨a.1,a.2.2⟩,fun a => ⟨a.1,hs a.1,a.2⟩⟩
  rw [he hx.sub,he hy.sub] at hpo
  have hb := h.cut (hx.minus hu h.left) (hy.minus hw h.right) hpo
  have hr := relation X Y U W
  have low {S T : Finset E} (hs : Side A p S) (ht : Side A q T)
      (hsub : (X ∩ Y) ∩ rim U W ⊆ rim S T) : width S T ≠ 3 := by
    intro h3
    have hle : (X ∩ Y) ∩ rim U W ⊆ (rim S T).filter (fun e => c e = i) :=
      fun e hh => mem_filter.mpr ⟨hsub hh,hi e (mem_inter.mp hh).2⟩
    have hh := card_le_card hle
    rw [color_three h hs ht hc h3] at hh
    omega
  have h₁ := low (hx.inter hu) (hy.inter hw) (by
    intro e hh
    simp only [mem_inter,mem_rim] at hh ⊢
    tauto)
  have h₂ := low (hx.minus hu h.left) (hy.minus hw h.right) (by
    intro e hh
    simp only [mem_sdiff,mem_inter,mem_rim] at hh ⊢
    tauto)
  omega

theorem Small.compatible (hs : Small A p q X Y) (h : Cubic A p q)
    (hc : Tait A p q c) (hu : Side A p U) (hw : Side A q W)
    (ht : width U W = 4) {i : Fin 3} (hi : ∀ e ∈ rim U W, c e = i) :
    Compatible A X Y U W := by
  by_contra hk
  unfold Compatible at hk
  simp only [not_or] at hk
  obtain ⟨hx,hy,hk',_⟩ := hs
  have ha := corner_lb h hx hy hk' hc hu hw hi hk.2.1 hk.2.2.2
  have hb := corner_lb h (hx.compl h.left) (hy.compl h.right) ((width_opp hx.sub hy.sub).trans hk')
    hc hu hw hi (by rw [sdiff_sdiff_eq_self hx.sub,sdiff_sdiff_eq_self hy.sub]; exact hk.1)
    (by rw [sdiff_sdiff_eq_self hx.sub,sdiff_sdiff_eq_self hy.sub]; exact hk.2.2.1)
  have hle := card_le_card (union_subset
    (show (X ∩ Y) ∩ rim U W ⊆ rim U W from inter_subset_right)
    (show ((A \ X) ∩ (A \ Y)) ∩ rim U W ⊆ rim U W from inter_subset_right))
  rw [card_union_of_disjoint (by
    exact disjoint_left.mpr fun _ hl hr =>
      (mem_sdiff.mp (mem_inter.mp (mem_inter.mp hr).1).1).2
        (mem_inter.mp (mem_inter.mp hl).1).1),rim_size] at hle
  omega

end CubicShores
