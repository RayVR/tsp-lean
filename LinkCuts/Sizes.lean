import LinkCuts.Rates
import LinkPairs.Minimum

/-!
# A direct cut test on a simple quotient

The lower bounds count only links outside the protected set.
They depend on the order of the smaller side of the cut.
-/

namespace RailBridge.SixBlock
open Finset Uniform Paired PairRank
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {S : Finset V} {l : V → I}
    {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

omit [Fintype V] in
private theorem two_ends {v x y : V} {e : E} (hv : v ∈ ({x,y} : Finset V))
    (h : e ∈ star g v \ border g {x,y}) :
    s((g e).1,(g e).2) = s(x,y) := by
  obtain ⟨hs,hb⟩ := mem_sdiff.mp h
  obtain ⟨hn,he⟩ := star_ends.mp hs
  have hw := not_not.mp (mt mem_border.mpr hb)
  have hx : (g e).1 ∈ ({x,y} : Finset V) ∧ (g e).2 ∈ ({x,y} : Finset V) := by
    rcases he with he|he
    · exact ⟨he.symm ▸ hv, hw.mp (he.symm ▸ hv)⟩
    exact ⟨hw.mpr (he.symm ▸ hv), he.symm ▸ hv⟩
  simp only [mem_insert,mem_singleton] at hx
  rw [Sym2.eq_iff]
  rcases hx with ⟨h|h,h'|h'⟩ <;> first | exact .inl ⟨h,h'⟩ | exact .inr ⟨h,h'⟩ |
    exact False.elim (hn (h.trans h'.symm))

/-- Eight exits at one vertex, twelve at two and sixteen above two.
Loops from the contraction have no effect. -/
theorem simple_link_cuts
    (hs : Set.InjOn (fun e => s((g e).1,(g e).2)) {e | (g e).1 ≠ (g e).2})
    (hc : ∀ A : Finset V, A.Nonempty → A.card ≤ Aᶜ.card →
      min 16 (4 * A.card + 4) ≤ (border g A \ Z).card) : LinkCuts g Z := by
  apply link_cuts_of_sizes hc
  intro A ha _ _ v hv
  obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp ha
  apply card_le_one.mpr
  intro a h b h'
  exact hs (star_ends.mp (mem_sdiff.mp h).1).1 (star_ends.mp (mem_sdiff.mp h').1).1
    ((two_ends hv h).trans (two_ends hv h').symm)

theorem LinkCuts.bound (h : LinkCuts g Z) (A : Finset V) (ha : A.Nonempty)
    (hc : Aᶜ.Nonempty) : 8 ≤ (border g A).card := by
  rcases le_total A.card Aᶜ.card with hn|hn
  · exact (h.eight ha hn).trans (card_le_card sdiff_subset)
  rw [show border g A = border g Aᶜ by ext; simp [mem_border]; tauto]
  exact (h.eight hc (by rwa [compl_compl])).trans (card_le_card sdiff_subset)

theorem LinkCuts.degree [Nontrivial V] (h : LinkCuts g Z) (v : V) :
    8 ≤ (star g v).card := by
  obtain ⟨u,hu⟩ := exists_ne v
  rw [show star g v = border g {v} by ext; simp [Paired.star,border]]
  exact h.bound _ (singleton_nonempty _) ⟨u,by simp [hu]⟩

theorem LinkCuts.quartic (h : LinkCuts (Prod.map l l ∘ g) Z)
    (hd : ∀ v, (star g v).card = 4) (hl : Function.Surjective l)
    (hs : ∀ i, Separated g (block l i)) : Quartic g := by
  apply block_quartic hd hl hs
  rintro f ⟨u,v,hu⟩
  let A := univ.filter fun i => f i = f u
  have he : changes (Prod.map l l ∘ g) f = border (Prod.map l l ∘ g) A := by
    ext e
    let G := Prod.map l l ∘ g
    change e ∈ changes G f ↔ e ∈ border G A
    cases h₁ : f (G e).1 <;> cases h₂ : f (G e).2 <;> cases h₃ : f u <;>
      simp [changes,A,mem_border,h₁,h₂,h₃]
  rw [he]
  exact le_trans (by decide : 3 ≤ 8) (h.bound _ ⟨u,by simp [A]⟩ ⟨v,by simp [A,hu.symm]⟩)

#print axioms simple_link_cuts
#print axioms LinkCuts.quartic

end
end RailBridge.SixBlock
