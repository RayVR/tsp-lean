import CubicLinks.Quotient

/-!
# Two cubic graphs with any perfect matching between them

All but six of the links can be protected. Two more edges of
each internal color can also be protected.
-/

namespace RailBridge.CubicLinks
open Finset Uniform Paired PairRank SixBlock
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {S : Finset V} {l : V → I}
    {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

variable {D : Finset V} {j : Fin 3} {i : I} {e : E} {a : Fin 4}

variable {b : V → Bool}

theorem Blocks.two_links (h : Blocks g k b) (hc : 6 ≤ (edges k 0 \ Z).card) :
    Function.Surjective b ∧ SixAcross g k Z := by
  obtain ⟨e,he⟩ := card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 6) hc)
  have hn := (h.link _).mp (mem_filter.mp (mem_sdiff.mp he).1).2
  have hb : Function.Surjective b := by
    intro i
    by_cases hh : b (g e).1 = i
    · exact ⟨_,hh⟩
    exact ⟨(g e).2,(Bool.eq_not_of_ne hn.symm).trans (Bool.eq_not_of_ne (Ne.symm hh)).symm⟩
  refine ⟨hb,(h.six_across_iff hb).mpr ?_⟩
  intro p
  by_cases hm : p false = p true
  · have hp : (univ.image p).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨u,_,rfl⟩ := mem_image.mp hx
      obtain ⟨v,_,rfl⟩ := mem_image.mp hy
      cases u <;> cases v <;> simp [hm]
    omega
  have hp : (univ.image p).card ≤ 2 := card_image_le.trans (by simp)
  refine le_trans (by omega : 6 * ((univ.image p).card - 1) ≤ 6) ?_
  refine hc.trans (card_le_card (sdiff_subset_sdiff ?_ Subset.rfl))
  intro a ha
  have hx := (h.link _).mp (mem_filter.mp ha).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  change p (b (g a).1) ≠ p (b (g a).2)
  cases hu : b (g a).1 <;> cases hv : b (g a).2 <;>
    simp [hu,hv,hm,Ne.symm hm] at hx ⊢

theorem Blocks.two_outside (h : Blocks g k b) (hb : Function.Surjective b) :
    Outside g b ∅ := by
  apply h.outside hb
  intro i p _ _ x hx y hy
  exact congrArg p ((Bool.eq_not_of_ne hx).trans (Bool.eq_not_of_ne hy).symm)

/-- No relation between the internal colorings or the orders
of the two cycles is necessary. -/
theorem two_blocks [Nonempty V] (h : Blocks g k b)
    (hz : ∀ j : Fin 3, (edges k j.succ ∩ Z).card ≤ 2)
    (hc : 6 ≤ (edges k 0 \ Z).card) : Quartic g ∧ TwelveTurns g Z := by
  obtain ⟨hb,hs⟩ := h.two_links hc
  exact h.walks (h.two_outside hb) (by simpa using hz) hs

theorem network [Nonempty V] (h : Blocks g k l) (hl : Function.Surjective l)
    (ho : ∀ i, Joins (Prod.map l l ∘ g) univ ({i} : Finset I)ᶜ)
    (hz : ∀ j : Fin 3, (edges k j.succ ∩ Z).card ≤ 2)
    (hc : ∀ p : I → V, 6 * ((univ.image p).card - 1) ≤
      (changes (Prod.map l l ∘ g) p \ Z).card) : Quartic g ∧ TwelveTurns g Z :=
  h.walks (h.no_cut_vertex hl ho) (by simpa using hz) ((h.six_across_iff hl).mpr hc)

#print axioms two_blocks
#print axioms network

end
end RailBridge.CubicLinks
