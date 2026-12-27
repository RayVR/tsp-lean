import LinkOrder.Realize
import LinkPairs.Minimum

/-!
# Three links to earlier blocks and two available for repair

The three links can go to different blocks. If each selected pair
of adjacent blocks has these links, connectivity alone suffices.
-/

namespace RailBridge.SixBlock
open Finset Uniform Paired PairRank
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {S : Finset V} {l : V → I}
    {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

variable {A B : Finset V} {v : V} {a b : E} {z : V → Bool}
variable {p : V → E → Bool} {U W : Finset V} {T : V → Finset E}

theorem three_back [Nonempty V] (hd : ∀ v, (star g v).card = 4)
    (hz : ∀ e, z (g e).1 ≠ z (g e).2)
    (hl : Function.Surjective l) (hs : ∀ i, Separated g (block l i))
    (hi : ∀ i, (inside g (block l i) ∩ Z).card ≤ 6) (r : I)
    (h : ∀ A, ({r} : Finset I) ⊆ A → A ≠ univ → ∃ v ∉ A,
      3 ≤ (spokes (Prod.map l l ∘ g) A v).card ∧
      2 ≤ (spokes (Prod.map l l ∘ g) A v \ Z).card) :
    Quartic g ∧ TwelveTurns g Z := by
  have hg : Quartic g := by
    apply block_quartic hd hl hs
    rintro F ⟨x,y,hy⟩
    let A := univ.filter fun i => F i = F r
    have hn : A ≠ univ := by
      intro he
      have hf (i) : F i = F r := (mem_filter.mp (show i ∈ A by simp [he])).2
      exact hy ((hf x).trans (hf y).symm)
    obtain ⟨v,_,hv,_⟩ := h A (by simp [A]) hn
    refine hv.trans (card_le_card ?_)
    intro e he
    refine mem_filter.mpr ⟨mem_univ _,fun hh => ?_⟩
    exact mem_border.mp (mem_inter.mp he).2 (by simp only [A,mem_filter,mem_univ,hh])
  exact ⟨hg,ordered_links hg hz hl hs hi r (three_earlier _ h)⟩

variable {J : Type} [Fintype J] {d : J → I × I}

omit [Fintype V] [Fintype I] [DecidableEq V] in
private theorem parallel_spokes {A : Finset I} {x y : I} (hx : x ∉ A) (hy : y ∈ A)
    (g : E → V × V) (l : V → I) :
    parallelLinks g l (x,y) ⊆ spokes (Prod.map l l ∘ g) A x := by
  have hn : x ≠ y := by rintro rfl; contradiction
  intro e h
  rcases Sym2.eq_iff.mp (mem_filter.mp h).2 with ⟨ha,hb⟩|⟨ha,hb⟩ <;>
    simp [spokes,star_ends,mem_border,ha,hb,hx,hy,hn,hn.symm]

/-- The spanning graph needs no upper degree bound.
Only two of the three links at each adjacency must be available. -/
theorem triple_network [Nonempty V] (hd : ∀ v, (star g v).card = 4)
    (hz : ∀ e, z (g e).1 ≠ z (g e).2) (hl : Function.Surjective l)
    (hs : ∀ i, Separated g (block l i)) (hc : Connected d univ)
    (hi : ∀ i, (inside g (block l i) ∩ Z).card ≤ 6)
    (ht : ∀ j, 3 ≤ (parallelLinks g l (d j)).card)
    (hu : ∀ j, 2 ≤ (parallelLinks g l (d j) \ Z).card) :
    Quartic g ∧ TwelveTurns g Z := by
  let r := l (Classical.arbitrary V)
  apply three_back hd hz hl hs hi r
  intro A hr hn
  obtain ⟨v,hv⟩ := not_forall.mp (mt eq_univ_iff_forall.mpr hn)
  have hh : ∃ j, ¬ ((d j).1 ∈ A ↔ (d j).2 ∈ A) := by
    by_contra! h
    have hw := hc (fun i => decide (i ∈ A)) (fun j _ => by simp [h j]) r v
    simp [singleton_subset_iff.mp hr,hv] at hw
  obtain ⟨j,hj⟩ := hh
  have hx : ∃ x ∉ A, parallelLinks g l (d j) ⊆ spokes (Prod.map l l ∘ g) A x := by
    by_cases hy : (d j).1 ∈ A
    · have hx : (d j).2 ∉ A := fun h => hj (iff_of_true hy h)
      refine ⟨_,hx,?_⟩
      simpa [parallelLinks,Sym2.eq_swap] using parallel_spokes hx hy g l
    exact ⟨_,hy,parallel_spokes hy (by tauto : (d j).2 ∈ A) g l⟩
  obtain ⟨x,hx,hs⟩ := hx
  exact ⟨x,hx,(ht j).trans (card_le_card hs),
    (hu j).trans (card_le_card (sdiff_subset_sdiff hs Subset.rfl))⟩

#print axioms three_back
#print axioms triple_network

end
end RailBridge.SixBlock
