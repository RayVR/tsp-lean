import CubicShores.Width

/-!
# Smaller graphs from cuts of size three and four

On each shore use the internal edges and the edges of the cut.
For four contacts use a spare edge name from the other shore.
-/

namespace CubicShores
open Finset

variable {E : Type} [DecidableEq E] {A : Finset E} {p q : E → Finset E}
    {X Y U W : Finset E}


theorem Small.close (hs : Small A p q X Y) (h : Cubic A p q) :
    Frame A p q X Y (X ∪ Y) ∧ (X ∪ Y).card < A.card := by
  obtain ⟨hx,hy,hw,_,hr⟩ := hs
  have hsub := union_subset hx.sub hy.sub
  have ht : (X ∪ Y).card < A.card := by
    have he := card_sdiff_add_card_eq_card hx.sub
    have hf := card_sdiff_add_card_eq_card hy.sub
    have hi := width_eq X Y
    have hu := card_union_add_card_inter X Y
    omega
  refine ⟨⟨hsub,hx,hy,subset_union_left,subset_union_right,?_,?_,?_,hr⟩,ht⟩
  · rcases three_counts h hx hy hw with ⟨hh,_⟩|⟨_,hh⟩
    · exact Or.inl (union_eq_left.mpr hh).symm
    right
    rwa [union_comm,union_sdiff_right]
  · rcases three_counts h hx hy hw with ⟨_,hh⟩|⟨hh,_⟩
    · right
      rwa [union_sdiff_right]
    exact Or.inl (union_eq_right.mpr hh).symm
  · intro hl hq
    rcases three_counts h hx hy hw with ⟨hh,_⟩|⟨hh,_⟩
    · exact (hl (union_eq_left.mpr hh).symm).elim
    exact (hq (union_eq_right.mpr hh).symm).elim

structure Four (A : Finset E) (p q : E → Finset E) (X Y : Finset E) : Prop where
  x : Side A p X
  y : Side A q Y
  cut : width X Y = 4
  large : 6 < X.card + Y.card
  rest : 6 < (A \ X).card + (A \ Y).card

theorem Four.opp (hf : Four A p q X Y) (h : Cubic A p q) :
    Four A p q (A \ X) (A \ Y) :=
  ⟨hf.x.compl h.left, hf.y.compl h.right,(width_opp hf.x.sub hf.y.sub).trans hf.cut,
    hf.rest,by rw [sdiff_sdiff_eq_self hf.x.sub,sdiff_sdiff_eq_self hf.y.sub]; exact hf.large⟩

theorem Four.close (hf : Four A p q X Y) (h : Cubic A p q) (hb : Brace A p q) :
    ∃ d ∈ A \ (X ∪ Y), Frame A p q X Y (insert d (X ∪ Y)) ∧
      (insert d (X ∪ Y)).card < A.card := by
  have hs := union_subset hf.x.sub hf.y.sub
  have he := card_sdiff_add_card_eq_card hf.x.sub
  have hg := card_sdiff_add_card_eq_card hf.y.sub
  have hi := width_eq X Y
  have hu := card_union_add_card_inter X Y
  have hr := hf.rest
  have ha := hf.cut
  have hc := card_sdiff_add_card_eq_card hs
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (A \ (X ∪ Y)).card by omega)
  obtain ⟨hdA,hdn⟩ := mem_sdiff.mp hd
  have hd' := card_insert_of_not_mem hdn
  have h₁ := subset_insert d (X ∪ Y)
  have h₂ := subset_union_left.trans h₁
  have h₃ := subset_union_right.trans h₁
  obtain ⟨_,_,heq⟩ := four_counts h hf.x hf.y ha
  refine ⟨d,hd,⟨insert_subset hdA hs,hf.x,hf.y,h₂,h₃,Or.inr ?_,Or.inr ?_,
    fun _ _ => ⟨⟨d,mem_sdiff.mpr ⟨mem_insert_self _ _,hdn⟩⟩,hb,hf.large⟩,by omega⟩,by omega⟩
  · have := card_sdiff_add_card_eq_card h₂
    omega
  have := card_sdiff_add_card_eq_card h₃
  omega

end CubicShores
