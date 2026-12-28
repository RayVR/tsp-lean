import CubicShores.Glue
import CubicShores.Paint

/-!
# Prescribe the order at four contacts

A coloring of the outside gives the same two colors at both types of
contact. Choose one pair of equal color. Prescribe this pair on the
inside. A permutation of the colors then gives agreement at all four
contacts.
-/

namespace CubicShores
open Finset

variable {E : Type} [DecidableEq E] {A : Finset E} {p q : E → Finset E}
    {X Y U W : Finset E}

variable {B C : Finset E} {c d : E → Fin 3}

def TwoPairs (c : E → Fin 3) (S T : Finset E) : Prop :=
  Set.InjOn c ↑S ∧ Set.InjOn c ↑T ∧ ∀ e ∈ S, ∃ f ∈ T, c e = c f

theorem Frame.contacts (hf : Frame A p q X Y B)
    (hc : Colors B (cap B p X) c) : Set.InjOn c ↑(Y \ X) := by
  intro e he f hh heq
  obtain ⟨hey,hex⟩ := mem_sdiff.mp he
  have hi := hc.distinct (hf.ys hey)
  rw [extra B p hex] at hi
  exact hi (mem_sdiff.mpr ⟨hf.ys hey,hex⟩)
    (mem_sdiff.mpr ⟨hf.ys (mem_sdiff.mp hh).1,(mem_sdiff.mp hh).2⟩) heq

theorem Frame.pairs (hf : Frame A p q X Y B) (h : Cubic A p q)
    (hc : Tait B (cap B p X) (cap B q Y) c) (hw : width X Y = 4) :
    TwoPairs c (Y \ X) (X \ Y) := by
  refine ⟨hf.contacts hc.1,hf.symm.contacts hc.2,?_⟩
  intro e he
  have ha := color_difference (hf.cubic h) (hf.x.lower (Subset.refl _) hf.xs)
    (hf.y.lower (Subset.refl _) hf.ys) hc (c e)
  have hb := (four_counts h hf.x hf.y hw).2.2
  have ht : 0 < ((Y \ X).filter fun f => c f = c e).card :=
    card_pos.mpr ⟨e,mem_filter.mpr ⟨he,rfl⟩⟩
  obtain ⟨f,hf⟩ := card_pos.mp
    (show 0 < ((X \ Y).filter fun f => c f = c e).card by omega)
  exact ⟨f,(mem_filter.mp hf).1,(mem_filter.mp hf).2.symm⟩

theorem Frame.one_pair (hf : Frame A p q X Y B) (h : Cubic A p q)
    {a b s : E} (ha : a ∈ Y \ X) (hb : b ∈ X \ Y) (hs : s ∈ B \ (X ∪ Y)) :
    ∃ c, Tait B (cap B p X) (cap B q Y) c ∧ c a = c b := by
  obtain ⟨hay,hax⟩ := mem_sdiff.mp ha
  obtain ⟨hbx,hby⟩ := mem_sdiff.mp hb
  obtain ⟨hs,hn⟩ := mem_sdiff.mp hs
  apply (hf.cubic h).pair (d := s) (hf.ys hay) (hf.xs hbx)
  · rw [extra B p hax,original B p hbx]
    intro heq
    have hm := h.left.self (hf.x.sub hbx)
    rw [← heq] at hm
    exact (mem_sdiff.mp hm).2 hbx
  · rw [original B q hay,extra B q hby]
    intro heq
    have hm := h.right.self (hf.y.sub hay)
    rw [heq] at hm
    exact (mem_sdiff.mp hm).2 hay
  · rw [extra B p hax]
    exact mem_sdiff.mpr ⟨hs,fun hx => hn (mem_union_left _ hx)⟩
  rw [extra B q hby]
  exact mem_sdiff.mpr ⟨hs,fun hy => hn (mem_union_right _ hy)⟩

private theorem agree_other {c d : E → Fin 3} {a b : E}
    (hc : TwoPairs c X Y) (hd : TwoPairs d X Y) (hx : X.card = 2) (hy : Y.card = 2)
    (ha : a ∈ X) (hb : b ∈ Y) (hc' : c a = c b) (hd' : d a = d b)
    (heq : ∀ e ∈ X, c e = d e) : ∀ f ∈ Y, c f = d f := by
  have h₀ : c b = d b := hc'.symm.trans ((heq a ha).trans hd')
  obtain ⟨l,r,hne,he⟩ := card_eq_two.mp hx
  obtain ⟨e,he,hne'⟩ : ∃ e ∈ X, e ≠ a := by
    by_cases hl : l = a
    · exact ⟨r,by simp [he],hl ▸ Ne.symm hne⟩
    exact ⟨l,by simp [he],hl⟩
  obtain ⟨f,hf,hc₁⟩ := hc.2.2 e he
  obtain ⟨g,hg,hd₁⟩ := hd.2.2 e he
  have hnf : b ≠ f := by
    rintro rfl
    exact hne' (hc.1 he ha (hc₁.trans hc'.symm))
  have hng : b ≠ g := by
    rintro rfl
    exact hne' (hd.1 he ha (hd₁.trans hd'.symm))
  have hh := eq_of_subset_of_card_le (show ({b,f} : Finset E) ⊆ Y from
    insert_subset hb (singleton_subset_iff.mpr hf)) (by simp [hy,hnf])
  rw [← hh,mem_insert,mem_singleton] at hg
  have hhg := hg.resolve_left (Ne.symm hng)
  subst g
  rw [← hh]
  intro t ht
  rcases mem_insert.mp ht with rfl|ht
  · exact h₀
  obtain rfl := mem_singleton.mp ht
  exact hc₁.symm.trans ((heq e he).trans hd₁)

theorem align_four (hf : Frame A p q X Y B) (hg : Frame A p q (A \ X) (A \ Y) C)
    (h : Cubic A p q) (hd : Tait C (cap C p (A \ X)) (cap C q (A \ Y)) d)
    (hw : width X Y = 4) {s : E} (hs : s ∈ B \ (X ∪ Y)) :
    ∃ c, Tait B (cap B p X) (cap B q Y) c ∧ ∀ e ∈ rim X Y, c e = d e := by
  have hh := hg.symm.pairs h.symm hd.symm
    ((width_opp hf.y.sub hf.x.sub).trans ((width_comm Y X).trans hw))
  rw [diff_opp hf.x.sub hf.y.sub,diff_opp hf.y.sub hf.x.sub] at hh
  obtain ⟨hx,hy,_⟩ := four_counts h hf.x hf.y hw
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (Y \ X).card by omega)
  obtain ⟨b,hb,hd'⟩ := hh.2.2 a ha
  obtain ⟨c,hc,hc'⟩ := hf.one_pair h ha hb hs
  obtain ⟨g,hg⟩ := align (hf.contacts hc.1) hh.1
  have hc₁ := hc.permute g
  have ht := agree_other (hf.pairs h hc₁ hw) hh hy hx ha hb (congrArg g hc') hd' hg
  refine ⟨_,hc₁,fun e he => ?_⟩
  exact (mem_union.mp he).elim (ht e) (hg e)

end CubicShores
