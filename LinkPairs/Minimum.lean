import LinkPairs.Selection

/-!
# Minimum cut four for blocks with triple links

A cut that splits a block has at least three internal edges.
A cut of whole blocks crosses all links of a selected adjacency.
Each cut has even size.
-/

namespace RailBridge.SixBlock
open Finset Uniform Paired PairRank
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {S : Finset V} {l : V → I}
    {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

variable {J : Type} [Fintype J] {z : V → Bool} {d : J → I × I} {u : J × Bool → E}

omit [Fintype I] in
theorem triple_quartic (hd : ∀ v, (star g v).card = 4) (hl : Function.Surjective l)
    (hs : ∀ i, Separated g (block l i)) (hc : Connected d univ)
    (ht : ∀ j, 3 ≤ (parallelLinks g l (d j)).card) : Quartic g := by
  refine ⟨hd,fun f hf => ?_⟩
  let U := univ.filter fun v => f v = true
  have he : (border g U).card = boundary g f := by
    rw [card_border_boundary,show (fun v => decide (v ∈ U)) = f by funext v; simp [U]]
  rw [← he]
  obtain ⟨m,hm⟩ := quartic_border_even g U (fun v _ => hd v)
  by_contra! hh
  have hn (T : Finset E) (hs : 3 ≤ T.card) (ht : T ⊆ border g U) : False := by
    have := card_le_card ht
    omega
  have hu (e) (h : f (g e).1 ≠ f (g e).2) : e ∈ border g U := by
    simpa [mem_border,U] using h
  choose r hr using hl
  let F := f ∘ r
  have hflat (v : V) : f v = F (l v) := by
    by_contra hv
    let A := (block l (l v)).filter fun x => f x = f v
    have ha : A.Nonempty := ⟨v,by simp [A]⟩
    have hne : A ≠ block l (l v) := by
      intro hi
      have hw : r (l v) ∈ A := hi.symm ▸ mem_block.mpr (hr _)
      exact hv (mem_filter.mp hw).2.symm
    apply hn _ ((hs (l v)).three (filter_subset _ _) ha hne)
    intro e h
    apply hu
    intro heq
    obtain ⟨hi,hb⟩ := mem_inter.mp h
    obtain ⟨h₁,h₂⟩ := mem_inside.mp hi
    exact mem_border.mp hb (by simp only [A,mem_filter,h₁,h₂,heq])
  have hsame := hc F (by
    intro j _
    by_contra hj
    apply hn _ (ht j)
    intro e h
    apply hu
    rw [hflat,hflat (g e).2]
    rcases Sym2.eq_iff.mp (mem_filter.mp h).2 with ⟨ha,hb⟩|⟨ha,hb⟩
    · rwa [ha,hb]
    rw [ha,hb]
    exact Ne.symm hj)
  obtain ⟨u,v,hv⟩ := hf
  exact hv ((hflat u).trans ((hsame _ _).trans (hflat v).symm))

#print axioms triple_quartic

end
end RailBridge.SixBlock
