import CubicLinks.Mixed

/-!
# Six available links per new part imply minimum cut four
-/

namespace RailBridge.CubicLinks
open Finset Uniform Paired PairRank SixBlock
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {S : Finset V} {l : V → I}
    {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

variable {D : Finset V} {j : Fin 3} {i : I} {e : E} {a : Fin 4}

variable {f : V → Bool}

omit [Fintype I] in
theorem SixAcross.six (hc : SixAcross g k Z)
    (hf : ∀ e, k e ≠ 0 → f (g e).1 = f (g e).2) (hn : PathSubtour.Nonconstant f) :
    6 ≤ (changes g f).card := by
  obtain ⟨x,y,hxy⟩ := hn
  have he : x ≠ y := fun e => hxy (congrArg f e)
  let m (b : Bool) := if b then x else y
  have hm : m (f x) ≠ m (f y) := by
    cases ha : f x <;> cases hb : f y <;> simp [m,he,Ne.symm he,ha,hb] at hxy ⊢
  have hh := hc (m ∘ f) fun e h => congrArg m (hf e h)
  have ht : 1 < (univ.image (m ∘ f)).card := one_lt_card.mpr
    ⟨_,mem_image_of_mem _ (mem_univ x),_,mem_image_of_mem _ (mem_univ y),hm⟩
  refine le_trans (by omega : 6 ≤ 6 * ((univ.image (m ∘ f)).card - 1)) ?_
  refine hh.trans (card_le_card ?_)
  intro e h
  exact mem_filter.mpr ⟨mem_univ _,mt (congrArg m) (mem_filter.mp (mem_sdiff.mp h).1).2⟩

omit [Fintype I] in
theorem Blocks.quartic (h : Blocks g k l) (hc : SixAcross g k Z) : Quartic g := by
  refine ⟨h.degree, fun f hn => ?_⟩
  rw [← changes_bool]
  by_cases hm : ∃ i, Mixed l f i
  · obtain ⟨i,hi⟩ := hm
    by_contra! hh
    have ho : Even (changes g f).card := by
      let U := univ.filter fun v => f v
      have he : changes g f = border g U := by ext e; simp [changes,mem_border,U]
      rw [he]
      exact quartic_border_even _ _ fun v _ => h.degree v
    obtain ⟨m,he⟩ := ho
    have hs : ¬ (univ.image (@Fin.succ 3)) ⊆ (changes g f).image k := by
      intro hs
      have hw := (card_le_card hs).trans card_image_le
      rw [card_image_of_injective _ (Fin.succ_injective _),card_univ,Fintype.card_fin] at hw
      omega
    obtain ⟨_,hx,hx'⟩ := not_subset.mp hs
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    apply Nat.not_le.mpr hh
    apply hi.four (j := j) h
    intro e he
    by_contra hv
    exact hx' (mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,hv⟩,he⟩)
  refine le_trans (by decide : 4 ≤ 6) (hc.six ?_ hn)
  intro e he
  have hx := of_not_not (mt (h.link e).mpr he)
  exact of_not_not fun hf => hm ⟨_,_,mem_block.mpr hx,_,mem_block.mpr rfl,hf⟩

#print axioms Blocks.quartic

end
end RailBridge.CubicLinks
