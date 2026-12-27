import LinkPairs.Direction
import LinkPairs.Network

/-!
# A spanning graph of paired links

An edge of the spanning graph corresponds to two links of the
original graph. An orientation fixes the first color bit on every
selected link. The two spanning sets then pay for the quotient.
-/

namespace RailBridge.SixBlock
open Finset Uniform Paired PairRank
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {S : Finset V} {l : V → I}
    {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

variable {J : Type} [Fintype J] {z : V → Bool} {d : J → I × I} {u : J × Bool → E}

theorem LinkSelection.proper (h : LinkSelection g l z d u) (hg : Quartic g)
    (hz : ∀ e, z (g e).1 ≠ z (g e).2) (hs : ∀ i, Separated g (block l i))
    (hd : ∀ i, (star d i).card ≤ 12) :
    ∃ k, Proper g k ∧ ∀ j, k (u (j,true)) ≠ k (u (j,false)) := by
  have hm : univ.image u ⊆ changes g l := by
    intro e he
    obtain ⟨⟨j,b⟩,_,rfl⟩ := mem_image.mp he
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases Sym2.eq_iff.mp (mem_filter.mp (h.between j b)).2 with ⟨hi,hj⟩|⟨hi,hj⟩
    · rw [hi,hj]
      exact h.distinct j
    rw [hi,hj]
    exact (h.distinct j).symm
  obtain ⟨p,q,he,hp,hq,hn⟩ := h.directions hz
  obtain ⟨k,hk,hc⟩ := he.colors hg hz hm hs (fun i => (hp i).trans (hq i).symm)
    (fun i => (hp i).trans_le (hd i))
  exact ⟨k,hk,fun j => hc _ (mem_image_of_mem _ (mem_univ _))
    _ (mem_image_of_mem _ (mem_univ _)) (hn j)⟩

omit [Fintype I] [Fintype V] [DecidableEq V] in
private theorem selected_connected (hc : Connected d univ) (a : J → E)
    (ha : ∀ j, a j ∈ parallelLinks g l (d j)) :
    Connected (Prod.map l l ∘ g) (univ.image a) := by
  intro f hf
  apply hc
  intro j _
  have hh : f (l (g (a j)).1) = f (l (g (a j)).2) := hf _ (mem_image_of_mem _ (mem_univ j))
  rcases Sym2.eq_iff.mp (mem_filter.mp (ha j)).2 with ⟨hi,hj⟩|⟨hi,hj⟩
  · rwa [hi,hj] at hh
  rwa [hi,hj,eq_comm] at hh

theorem LinkSelection.walks [Nonempty V] (h : LinkSelection g l z d u) (hg : Quartic g)
    (hz : ∀ e, z (g e).1 ≠ z (g e).2) (hl : Function.Surjective l)
    (hs : ∀ i, Separated g (block l i))
    (hc : Connected d univ) (hd : ∀ i, (star d i).card ≤ 12)
    (hi : ∀ i, (inside g (block l i) ∩ Z).card ≤ 6) (hu : ∀ w, u w ∉ Z) :
    TwelveTurns g Z := by
  obtain ⟨k,hk,hp⟩ := h.proper hg hz hs hd
  let A (b : Bool) := univ.image (fun j => u (j,b))
  have hs' (b) : Connected (Prod.map l l ∘ g) (A b) :=
    selected_connected hc _ (fun j => h.between j b)
  have ho (b) : OtherColor (Prod.map l l ∘ g) k (A b) := by
    intro e he
    obtain ⟨j,_,rfl⟩ := mem_image.mp he
    refine ⟨u (j,!b),((mem_filter.mp (h.between j b)).2.trans
      (mem_filter.mp (h.between j (!b))).2.symm),?_⟩
    cases b
    · exact (hp j).symm
    exact hp j
  apply colored_turns hg hl hs hk hi (hs' true) (hs' false) (ho true) (ho false)
  · apply disjoint_left.mpr
    intro e he hf
    obtain ⟨a,_,rfl⟩ := mem_image.mp he
    obtain ⟨b,_,hh⟩ := mem_image.mp hf
    exact Bool.false_ne_true (congrArg Prod.snd (h.inject hh))
  apply disjoint_left.mpr
  intro e he hf
  rcases mem_union.mp he with he|he <;> obtain ⟨j,_,rfl⟩ := mem_image.mp he <;> exact hu _ hf

#print axioms LinkSelection.proper
#print axioms LinkSelection.walks

end
end RailBridge.SixBlock
