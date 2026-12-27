import ShoreSums.Boundaries
import SixBlocks.Projection

/-!
# Project a family of shores to the quotient

Select a block for a shore only if it has a strict majority there.
For each link in the projected cut, charge the initial cut or
one end in a minority. The internal cuts cover the latter cost.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section
open scoped Classical

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {l : V → I}
    {A B : Finset V} {w r : ℕ}

/-- Blocks with a strict majority of their vertices in A. -/
def majorities (l : V → I) (A : Finset V) : Finset I :=
  univ.filter fun i => (block l i).card < 2 * (block l i ∩ A).card

theorem mem_majorities {i : I} : i ∈ majorities l A ↔
    (block l i).card < 2 * (block l i ∩ A).card := by simp [majorities]

theorem disjoint_majorities (l : V → I) (hd : Disjoint A B) :
    Disjoint (majorities l A) (majorities l B) := by
  refine disjoint_left.mpr fun i ha hb => ?_
  have h := card_le_card (show (block l i ∩ A) ∪ (block l i ∩ B) ⊆ block l i from
    union_subset inter_subset_left inter_subset_left)
  rw [card_union_of_disjoint (hd.mono inter_subset_right inter_subset_right)] at h
  rw [mem_majorities] at ha hb
  omega

def minoritySide (l : V → I) (A : Finset V) (i : I) : Finset V :=
  if i ∈ majorities l A then block l i \ A else block l i ∩ A

theorem minority_size (l : V → I) (A : Finset V) (i : I) :
    minoritySide l A i ⊆ block l i ∧
      2 * (minoritySide l A i).card ≤ (block l i).card := by
  have h := card_inter_add_card_sdiff (block l i) A
  unfold minoritySide
  split
  · next hi => exact ⟨sdiff_subset,by rw [mem_majorities] at hi; omega⟩
  next hi => exact ⟨inter_subset_left,by rw [mem_majorities] at hi; omega⟩

theorem minority_across (g : E → V × V) (l : V → I) (A : Finset V) (i : I) :
    across g (block l i) (minoritySide l A i) = inside g (block l i) ∩ border g A := by
  ext e
  by_cases he : e ∈ inside g (block l i)
  · obtain ⟨h1,h2⟩ := mem_inside.mp he
    simp only [across,mem_inter,he,true_and,mem_border,minoritySide]
    split <;> simp [h1,h2]
    tauto
  simp [across,he]

/-- Count each link at a minority vertex in its own block. -/
def movedLinks (g : E → V × V) (l : V → I) (A : Finset V) (i : I) :=
  border g (block l i) ∩ border g (minoritySide l A i)

theorem majority_cut (g : E → V × V) (l : V → I) (A : Finset V) :
    (border (Prod.map l l ∘ g) (majorities l A)).card +
      (∑ i, (across g (block l i) (minoritySide l A i)).card) ≤
      (border g A).card + ∑ i, (movedLinks g l A i).card := by
  let Q := majorities l A
  let P := border g A
  have ht : (∑ i, (across g (block l i) (minoritySide l A i)).card) +
      (P ∩ changes g l).card = P.card := by
    simpa only [minority_across,sum_const,smul_eq_mul,mul_one] using
      SixBlock.internal_count g l P (fun _ => (1 : ℕ))
  have hc : border (Prod.map l l ∘ g) Q ⊆ (P ∩ changes g l) ∪ univ.biUnion (movedLinks g l A) := by
    intro e he
    have hq : ¬(l (g e).1 ∈ Q ↔ l (g e).2 ∈ Q) := mem_border.mp he
    have hn : l (g e).1 ≠ l (g e).2 := fun h => hq (by rw [h])
    by_cases hp : e ∈ border g A
    · exact mem_union_left _ (mem_inter.mpr ⟨hp,mem_filter.mpr ⟨mem_univ _,hn⟩⟩)
    have hf := not_not.mp (mt mem_border.mpr hp)
    apply mem_union_right
    by_cases h : (g e).1 ∈ A ↔ l (g e).1 ∈ Q
    · apply mem_biUnion.mpr
      refine ⟨l (g e).2,mem_univ _,mem_inter.mpr ⟨by simp [mem_border,hn],?_⟩⟩
      unfold Q at *
      simp only [minoritySide,mem_border]
      split <;> simp only [mem_sdiff,mem_inter,mem_block,hn] <;> tauto
    refine mem_biUnion.mpr ⟨l (g e).1,mem_univ _,
      mem_inter.mpr ⟨by simp [mem_border,Ne.symm hn],?_⟩⟩
    unfold Q at *
    simp only [minoritySide,mem_border]
    split <;> simp only [mem_sdiff,mem_inter,mem_block,Ne.symm hn] <;> tauto
  have hm := ((card_le_card hc).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left card_biUnion_le _)
  unfold Q P at *
  omega

#print axioms majority_cut

end
end RailBridge.FactorSwap
