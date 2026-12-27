import LinkPairs.Colors

/-!
# Select two of three parallel links

Use a simple connected graph on the blocks. On each of its edges,
two of three links have their first ends in the same bipartition class.
Orient these two links in opposite directions.
-/

namespace RailBridge.SixBlock
open Finset Uniform Paired PairRank
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {S : Finset V} {l : V → I}
    {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

variable {J : Type} [Fintype J] {z : V → Bool} {d : J → I × I} {u : J × Bool → E}

/-- All original edges between a specified pair of blocks. -/
def parallelLinks (g : E → V × V) (l : V → I) (t : I × I) : Finset E :=
  univ.filter fun e => s(l (g e).1,l (g e).2) = s(t.1,t.2)

/-- Two disjoint selections. At the first block of each edge,
the two selected ends have the same class. -/
structure LinkSelection (g : E → V × V) (l : V → I) (z : V → Bool)
    (d : J → I × I) (u : J × Bool → E) : Prop where
  distinct : ∀ j, (d j).1 ≠ (d j).2
  inject : Function.Injective u
  between : ∀ j b, u (j,b) ∈ parallelLinks g l (d j)
  same : ∀ j, z (pin g (block l (d j).1) (u (j,true))) =
    z (pin g (block l (d j).1) (u (j,false)))

omit [Fintype I] [Fintype J] in
theorem select_two (z : V → Bool) (hn : ∀ j, (d j).1 ≠ (d j).2)
    (hd : Function.Injective (fun j => s((d j).1,(d j).2)))
    (ht : ∀ j, 3 ≤ (parallelLinks g l (d j) \ Z).card) :
    ∃ u : J × Bool → E, LinkSelection g l z d u ∧ ∀ i, u i ∉ Z := by
  have h (j) : ∃ a ∈ parallelLinks g l (d j) \ Z, ∃ b ∈ parallelLinks g l (d j) \ Z,
      a ≠ b ∧ z (pin g (block l (d j).1) a) = z (pin g (block l (d j).1) b) := by
    apply exists_ne_map_eq_of_card_lt_of_maps_to (t := (univ : Finset Bool))
      (f := fun e => z (pin g (block l (d j).1) e)) _ (by simp)
    rw [card_univ,Fintype.card_bool]
    exact ht j
  choose a ha b hb he hs using h
  let u := fun i : J × Bool => if i.2 then a i.1 else b i.1
  have hu (j c) : u (j,c) ∈ parallelLinks g l (d j) \ Z := by
    cases c
    · exact hb j
    exact ha j
  refine ⟨u,⟨hn,?_,fun j c => (mem_sdiff.mp (hu j c)).1,hs⟩,
    fun i => (mem_sdiff.mp (hu i.1 i.2)).2⟩
  rintro ⟨i,c⟩ ⟨j,f⟩ hij
  have h₁ := (mem_filter.mp (mem_sdiff.mp (hu i c)).1).2
  have h₂ := (mem_filter.mp (mem_sdiff.mp (hu j f)).1).2
  rw [hij] at h₁
  have : i = j := hd (h₁.symm.trans h₂)
  subst j
  cases c <;> cases f <;> simp [u,he i,(he i).symm] at hij ⊢

omit [Fintype I] [DecidableEq E] in
theorem parallel_ends {e : E} {i j : I} (hn : i ≠ j) (he : e ∈ parallelLinks g l (i,j)) :
    let a := pin g (block l i) e
    let b := pin g (block l j) e
    l a = i ∧ l b = j ∧
      ((a = (g e).1 ∧ b = (g e).2) ∨ (a = (g e).2 ∧ b = (g e).1)) := by
  rcases Sym2.eq_iff.mp (mem_filter.mp he).2 with ⟨ha,hb⟩|⟨ha,hb⟩ <;>
    simp [pin,ha,hb,hn,Ne.symm hn]

#print axioms select_two

end
end RailBridge.SixBlock
