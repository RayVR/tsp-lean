import CubicShores.Protect

/-!
# Protect a compatible family of cuts in a cubic bipartite graph

First split at any nontrivial cut of size three. If none exists,
split at a smallest requested shore of size four. Color the outside
first. Its order at the contacts fixes the request for the inside.
-/

namespace CubicShores
open Finset

variable {E : Type} [DecidableEq E] {A : Finset E} {p q : E → Finset E}
    {X Y U W : Finset E}

/-- No prescribed four-edge cut is monochromatic. -/
theorem protect (h : Cubic A p q) {P : Finset E → Finset E → Prop} (hl : Family A P) :
    ∃ c, Tait A p q c ∧ Protected A p q P c := by
  induction n : A.card using Nat.strong_induction_on generalizing A p q P with
  | h n ih =>
    subst n
    by_cases hb : Brace A p q
    · by_cases hs : ∃ X Y, Four A p q X Y ∧ EitherSide A P X Y
      · obtain ⟨X,Y,hs,hp,hmin⟩ := smallest hs
        obtain ⟨s,hs',hf,_⟩ := hs.close h hb
        obtain ⟨_,_,hg,hlt⟩ := (hs.opp h).close h hb
        obtain ⟨d,hd,hr⟩ := ih _ hlt (hg.cubic h) (hl.down hg) rfl
        obtain ⟨c,hc,heq⟩ := align_four hf hg h hd hs.cut
          (mem_sdiff.mpr ⟨mem_insert_self s _,(mem_sdiff.mp hs').2⟩)
        exact preserve h hf hg hc hd (hmin.protect h hs hf hc) hr heq (.inr ⟨hl,hp⟩)
      obtain ⟨c,hp,hq⟩ := color (by decide : 0 < 3) h.left h.right
      exact ⟨c,⟨hp,hq⟩,fun U W hP hu hw ht i hi =>
        hs ⟨U,W,mono_large h hu hw ⟨hp,hq⟩ ht i hi,.inl hP⟩⟩
    unfold Brace at hb
    obtain ⟨X,hx⟩ := not_forall.mp hb
    obtain ⟨Y,hy⟩ := not_forall.mp hx
    have hs := not_not.mp hy
    obtain ⟨hf,h₁⟩ := hs.close h
    obtain ⟨hg,h₂⟩ := (hs.opp h).close h
    obtain ⟨c,hc,hp⟩ := ih _ h₁ (hf.cubic h) (hl.down hf) rfl
    obtain ⟨d,hd,hr⟩ := ih _ h₂ (hg.cubic h) (hl.down hg) rfl
    obtain ⟨g,heq⟩ := align_three hf hg h hc hd hs.2.2.1
    exact preserve h hf hg (hc.permute g) hd (hp.permute g) hr heq (.inl hs.2.2.1)

#print axioms protect

end CubicShores
