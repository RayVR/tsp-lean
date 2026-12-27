import FactorSwaps.ShortChords
import CycleMidpoint.Minority

/-!
# A joint count for cycles of length six and eight

In a proper coloring an edge of color two cannot be a chord of the
cycle in colors zero and one. Its matching therefore sends the common
vertices to distinct vertices outside that cycle.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B : Finset V} {u v : V}
    {k : E → Fin 4}

omit [Fintype V] in
theorem degree_one (hl : ∀ e, (g e).1 ≠ (g e).2) (hp : Proper g k)
    (i : Fin 4) (S : Finset V) :
    S.card = (edges k i ∩ border g S).card + 2 * (edges k i ∩ inside g S).card := by
  simpa [hp.star] using CycleMidpoint.shore_degrees hl (edges k i) S

/-- Color two pairs each vertex on the first cycle with one outside it. -/
theorem Girth.half_outside (hg : Girth g 6) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hp : Proper g k) (ha : Closed g (firstPair k) A) (h8 : A.card ≤ 8)
    (hb : Closed g (edges k 2) B) :
    2 * (A ∩ B).card ≤ B.card := by
  let S := A ∩ B
  have hz : edges k 2 ∩ inside g S = ∅ := by
    refine eq_empty_iff_forall_not_mem.mpr fun j hj => ?_
    obtain ⟨h₁,h₂⟩ := mem_inside.mp (mem_inter.mp hj).2
    have hh := hg.no_chord (first_two hl hp) ha h8 (mem_inside.mpr
      ⟨(mem_inter.mp h₁).1,(mem_inter.mp h₂).1⟩ : j ∈ inside g A)
    have hc : k j = 2 := (mem_filter.mp (mem_inter.mp hj).1).2
    simp [hc] at hh
  have hsub : S ⊆ B := inter_subset_right
  have hdeg := degree_one hl hp 2 S
  have hcomp := degree_one hl hp 2 (B \ S)
  rw [hz,card_empty] at hdeg
  rw [hb.other hsub] at hcomp
  have hsize := card_sdiff_add_card_eq_card hsub
  change 2 * S.card ≤ B.card
  omega

theorem six_common (hg : Girth g 6) (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hp : Proper g k) (ha : Closed g (firstPair k) A) (hb : Closed g (nextPair k) B)
    (h8 : A.card ≤ 8) (h6 : B.card ≤ 6)
    (e f : E) (he : e ∈ firstPair k ∩ inside g A) (he' : e ∈ nextPair k ∩ inside g B)
    (hf : f ∈ firstPair k ∩ inside g A) (hf' : f ∈ nextPair k ∩ inside g B) : e = f := by
  let S := A ∩ B
  have hx : Closed g (edges k 2) B :=
    fun j hj => hb j (next_iff.mpr (.inr (mem_filter.mp hj).2))
  have hdeg : 2 * S.card ≤ B.card := hg.half_outside hl hp ha h8 hx
  have h0 := degree_one hl hp 0 S
  have hsmall : (edges k 0 ∩ inside g S).card ≤ 1 := by omega
  have hmem (j : E) (h : j ∈ firstPair k ∩ inside g A) (h' : j ∈ nextPair k ∩ inside g B) :
      j ∈ edges k 0 ∩ inside g S := by
    simp only [mem_inter,first_iff,next_iff,mem_inside] at h h'
    simp only [S,edges,mem_inter,mem_filter,mem_univ,true_and,mem_inside]
    exact ⟨by omega,⟨h.2.1,h'.2.1⟩,h.2.2,h'.2.2⟩
  exact card_le_one_iff.mp hsmall (hmem _ he he') (hmem _ hf hf')

open scoped Classical

/-- The two copies of the six-cycle indicator count the states before and after the switch. -/
theorem Girth.six_eight_count (hg : Girth g 6) (hl : ∀ e, (g e).1 ≠ (g e).2) (v : V) :
    (∑ k : Coloring g, short g 8 v (firstPair k.val)) +
      2 * ∑ k : Coloring g, short g 6 v (firstPair k.val) ≤ 2 * Fintype.card (Coloring g) := by
  refine switch_count hl v fun k ha hb => hg.exchange_one (by decide) hl k.property hb ?_
  exact six_common hg hl k.property (cell_closed _ _ _) (cell_closed _ _ _) ha hb

/-- Charges in units of one part in 120 of a connector. -/
def lengthFee (n : ℕ) : ℕ := if n ≤ 6 then 20 else if n ≤ 8 then 15 else if n ≤ 10 then 12 else 10

theorem lengthFee_le (n : ℕ) : lengthFee n ≤ 20 := by unfold lengthFee; split_ifs <;> decide

theorem lengthFee_mono {m n : ℕ} (h : m ≤ n) : lengthFee n ≤ lengthFee m := by
  unfold lengthFee
  split_ifs <;> omega

/-- The charge at each vertex has mean at most 35/2 in a specified color pair. -/
theorem Girth.fee_sum (hg : Girth g 6) (hl : ∀ e, (g e).1 ≠ (g e).2) (v : V) :
    2 * (∑ k : Coloring g, lengthFee (cell g (firstPair k.val) v).card) ≤
      35 * Fintype.card (Coloring g) := by
  have h : ∀ k : Coloring g,
      2 * (lengthFee (cell g (firstPair k.val) v).card : ℝ) ≤
        25 + 5 * (short g 8 v (firstPair k.val) + 2 * short g 6 v (firstPair k.val)) := by
    intro k
    unfold lengthFee short
    split_ifs <;> norm_num
    omega
  have hs := sum_le_sum (s := univ) fun k _ => h k
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,← mul_sum,
    sum_add_distrib,← mul_sum] at hs
  have ht : 2 * (∑ k : Coloring g, (lengthFee (cell g (firstPair k.val) v).card : ℝ)) ≤
      35 * Fintype.card (Coloring g) := by linarith only [hs,hg.six_eight_count hl v]
  exact_mod_cast ht

#print axioms Girth.six_eight_count
#print axioms Girth.fee_sum

end
end RailBridge.FactorSwap
