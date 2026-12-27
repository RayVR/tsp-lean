import CubicLinks.Budget

/-!
# Tests on the graph of blocks

For the exterior condition it suffices to delete one vertex of
the quotient at a time. A single extra edge on D is permitted.
-/

namespace RailBridge.CubicLinks
open Finset Uniform Paired PairRank SixBlock
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {S : Finset V} {l : V → I}
    {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

variable {D : Finset V} {j : Fin 3} {i : I} {e : E} {a : Fin 4}

omit [Fintype V] [Fintype I] [DecidableEq I] in
theorem across_zero (hp : Proper g k) (hb : ∀ e, k e = 0 ↔ l (g e).1 ≠ l (g e).2)
    (x : V) :
    ∃ e, k e = 0 ∧ ∃ y, l y ≠ l x ∧
      (((g e).1 = x ∧ (g e).2 = y) ∨ ((g e).2 = x ∧ (g e).1 = y)) := by
  obtain ⟨e,he⟩ := card_pos.mp (by rw [hp.star x 0]; decide :
    0 < (edges k 0 ∩ star g x).card)
  obtain ⟨ha,hx'⟩ := mem_inter.mp he
  have hz := (mem_filter.mp ha).2
  have hd := (hb e).mp hz
  refine ⟨e,hz,?_⟩
  rcases (star_ends.mp hx').2 with hx|hx
  · exact ⟨_,hx ▸ hd.symm,.inl ⟨hx,rfl⟩⟩
  exact ⟨_,hx ▸ hd,.inr ⟨hx,rfl⟩⟩

omit [Fintype I] in
theorem Blocks.outside (h : Blocks g k l) (hl : Function.Surjective l)
    (hc : ∀ i, ∀ p : I → Bool, (∀ e, l (g e).1 ≠ i → l (g e).2 ≠ i →
      p (l (g e).1) = p (l (g e).2)) →
      (∀ x ∈ D, ∀ y ∈ D, l x ≠ i → l y ≠ i → p (l x) = p (l y)) →
      ∀ a, a ≠ i → ∀ b, b ≠ i → p a = p b) : Outside g l D := by
  choose u hu using hl
  intro i f hf hD x y
  have hw (v) (hv : l v ≠ i) : f v = f (u (l v)) := by
    refine h.pairs (l v) 0 v (mem_block.mpr rfl) _ (mem_block.mpr (hu (l v))) f ?_
    intro e he
    have hh := mem_block.mp (mem_inside.mp (mem_inter.mp he).2).1
    exact hf e fun hi => hv (hh.symm.trans (mem_block.mp (mem_inside.mp hi).1))
  have ht : ∀ a, a ≠ i → ∀ b, b ≠ i → f (u a) = f (u b) := by
    refine hc i (f ∘ u) (fun e ha hb => ?_) (fun a ha b hb hx hy => ?_)
    · exact (hw _ ha).symm.trans ((hf e fun hi => ha
        (mem_block.mp (mem_inside.mp hi).1)).trans (hw _ hb))
    exact (hw _ hx).symm.trans ((hD a ha b hb).trans (hw _ hy))
  have hm (v) : ∃ a, a ≠ i ∧ f v = f (u a) := by
    by_cases hv : l v = i
    · obtain ⟨e,he,w,hn,hw'⟩ := across_zero h.proper h.link v
      have hz := hf e fun hi => (h.link e).mp he ((mem_block.mp (mem_inside.mp hi).1).trans
        (mem_block.mp (mem_inside.mp hi).2).symm)
      have hp : l w ≠ i := hv ▸ hn
      refine ⟨l w,hp,Eq.trans ?_ (hw w hp)⟩
      rcases hw' with ⟨ha,hb⟩|⟨ha,hb⟩
      · rwa [ha,hb] at hz
      rw [ha,hb] at hz
      exact hz.symm
    exact ⟨_,hv,hw _ hv⟩
  obtain ⟨a,ha,he⟩ := hm x
  obtain ⟨b,hb,hw⟩ := hm y
  exact he.trans ((ht a ha b hb).trans hw.symm)

theorem Blocks.no_cut_vertex (h : Blocks g k l) (hl : Function.Surjective l)
    (hc : ∀ i, Joins (Prod.map l l ∘ g) univ ({i} : Finset I)ᶜ) :
    Outside g l ∅ := by
  apply h.outside hl
  intro i p hp _ a ha b hb
  apply hc i a (by simp [ha]) b (by simp [hb]) p
  intro e he
  have hh := mem_inside.mp (mem_inter.mp he).2
  exact hp e (by simpa using hh.1) (by simpa using hh.2)

theorem Blocks.six_across_iff (h : Blocks g k l) (hl : Function.Surjective l) :
    SixAcross g k Z ↔ ∀ p : I → V, 6 * ((univ.image p).card - 1) ≤
      (changes (Prod.map l l ∘ g) p \ Z).card := by
  have ha (p : I → V) : univ.image (p ∘ l) = univ.image p := by
    rw [← image_image,image_univ_of_surjective hl]
  constructor
  · intro hc p
    rw [← ha]
    exact hc _ fun e he => congrArg p (of_not_not (mt (h.link e).mpr he))
  choose u hu using hl
  intro hc f hf
  have he : f = (f ∘ u) ∘ l := by
    funext v
    exact h.constant (j := 0) (fun e hh => hf e (false_iff.mp hh).1) (hu (l v)).symm
  rw [he,ha]
  exact hc (f ∘ u)

#print axioms Blocks.outside
#print axioms Blocks.no_cut_vertex
#print axioms Blocks.six_across_iff

end
end RailBridge.CubicLinks
