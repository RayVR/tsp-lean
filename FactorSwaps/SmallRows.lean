import FactorSwaps.LargeRows

/-!
# Components that avoid the large parts

An isolated component of size below ten is a chordless factor cycle.
A free edge outside the factor therefore forces a lower charge.
The vertices of a component that meets a large part pay no charge here.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X Y D : Finset E} {A B : Finset V} {u v : V}
    {k : E → Fin 4}

open scoped Classical

theorem sum_parts (g : E → V × V) (D : Finset E) (f : V → ℕ) :
    (∑ A ∈ (clusters g D univ).parts, ∑ v ∈ A, f v) = ∑ v, f v := by
  let P := clusters g D univ
  have hd : (↑P.parts : Set (Finset V)).PairwiseDisjoint id :=
    fun _ ha _ hb hh => P.disjoint ha hb hh
  exact (sum_biUnion (f := f) hd).symm.trans (by rw [P.biUnion_parts])

def smallFee (g : E → V × V) (D X : Finset E) (v : V) : ℕ :=
  let A := cell g (X ∪ D) v
  if (A ∩ large g D).Nonempty then 0 else lengthFee A.card

theorem fee_le (g : E → V × V) (D X : Finset E) (v : V) :
    smallFee g D X v ≤ lengthFee (cell g X v).card := by
  have h : cell g X v ⊆ cell g (X ∪ D) v :=
    ((cell_closed g _ v).restrict subset_union_left).contains (mem_cell _ _ _)
  unfold smallFee
  dsimp only
  split
  · exact Nat.zero_le _
  exact lengthFee_mono (card_le_card h)

theorem fee_zero (hv : v ∈ large g D) (X : Finset E) : smallFee g D X v = 0 :=
  if_pos (show (cell g (X ∪ D) v ∩ large g D).Nonempty from
    ⟨v,mem_inter.mpr ⟨mem_cell _ _ _,hv⟩⟩)

theorem fee_vanishes (hv : v ∉ large g D) {i : Duo}
    (hn : ¬Disjoint i.val ((portsTo g (large g D) v).image k)) :
    smallFee g D (factor k i) v = 0 := by
  obtain ⟨a,ha,h⟩ := not_disjoint_iff.mp hn
  obtain ⟨e,he,rfl⟩ := mem_image.mp h
  obtain ⟨hb,hs⟩ := mem_inter.mp he
  have he' : e ∈ factor k i ∪ D := mem_union_left _ (mem_factor.mpr ha)
  exact if_pos (show (cell g (factor k i ∪ D) v ∩ large g D).Nonempty from
    ⟨tip g v e,mem_inter.mpr
      ⟨((cell_closed g _ v).tip_iff hs he').mp (mem_cell _ _ _),(tip_in hv hs).mp hb⟩⟩)

theorem free_discount (hg : Girth g 6) (hx : Two g X)
    {e : E} (he : e ∈ inside g (cell g D v)) (hne : e ∉ X) :
    smallFee g D X v ≤ 12 := by
  let A := cell g (X ∪ D) v
  have hc : Closed g X A := (cell_closed _ _ _).restrict subset_union_left
  have hs : cell g D v ⊆ A :=
    ((cell_closed _ _ _).restrict subset_union_right).contains (mem_cell _ _ _)
  have h : 8 < A.card := by
    by_contra! ht
    obtain ⟨h₁,h₂⟩ := mem_inside.mp he
    exact hne (hg.no_chord hx hc ht (mem_inside.mpr ⟨hs h₁,hs h₂⟩))
  change (if (A ∩ large g D).Nonempty then 0 else lengthFee A.card) ≤ 12
  unfold lengthFee
  split_ifs <;> omega

private theorem fee_total (hg : Girth g 6) (hx : Two g X) (he : EvenParts g X)
    (ha : A ∈ (clusters g (X ∪ D) univ).parts) :
    120 ≤ 120 * (if (A ∩ large g D).Nonempty then 1 else 0) +
      ∑ v ∈ A, smallFee g D X v := by
  split
  · omega
  next hn =>
    have hc := (part_closed ha).restrict (show X ⊆ X ∪ D from subset_union_left)
    have h6 := hg.lower hx (mem_clusters.mp ha).1 hc
    obtain ⟨t,ht⟩ := hc.even he
    have h (v) (hv : v ∈ A) : smallFee g D X v = lengthFee A.card := by
      simp only [smallFee,cell,(clusters g (X ∪ D) univ).part_eq_of_mem ha hv,if_neg hn]
    rw [sum_congr rfl h,sum_const,smul_eq_mul]
    unfold lengthFee
    split_ifs <;> omega

theorem small_total (hg : Girth g 6) (hx : Two g X) (he : EvenParts g X) (D : Finset E) :
    120 * (clusters g (X ∪ D) univ).parts.card ≤
      120 * (hits g D X).card + ∑ v, smallFee g D X v := by
  have h := sum_le_sum (s := (clusters g (X ∪ D) univ).parts) fun _ h =>
    fee_total hg hx he h
  rw [sum_const,smul_eq_mul,mul_comm,sum_add_distrib,← mul_sum,← card_filter,sum_parts] at h
  exact h

#print axioms small_total

end
end RailBridge.FactorSwap
