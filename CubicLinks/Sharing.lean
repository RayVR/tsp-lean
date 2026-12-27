import CubicLinks.Blocks

/-!
# One matching for three different cycle partitions

A link pays at most one row. Count it once in the union of
the three boundaries. The condition gives an integral packing.
-/

namespace RailBridge.CubicLinks
open Finset Uniform Paired PairRank SixBlock
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {k : E → Fin 4} {P Z : Finset E}

open scoped Classical

/-- Test a partition of the cycles for each internal factor.
Only edges of color zero can pay these three rows. -/
def Shares (g : E → V × V) (k : E → Fin 4) (Z : Finset E) : Prop :=
  ∀ f : Fin 3 → V → V,
    (∀ j, ∀ e ∈ color (cut k j) false, f j (g e).1 = f j (g e).2) →
    2 * (∑ j, ((univ.image (f j)).card - 1)) ≤
      ((edges k 0 \ Z) ∩ univ.biUnion (fun j => changes g (f j))).card

/-- The test counts distinct links, even when the same link
crosses all three partitions. -/
theorem Shares.iff_pack [Nonempty V] (hg : Connected g univ) :
    Shares g k Z ↔
      ∃ F : Bool × Fin 3 → Finset E,
        (∀ i, Connected g (color (cut k i.2) false ∪ F i)) ∧
        ∀ e, copies F e ≤ if e ∈ edges k 0 \ Z then 1 else 0 := by
  rw [← repair_counts_iff (S := fun i : Bool × Fin 3 => color (cut k i.2) false)
    (g := fun _ => g) (b := fun e => if e ∈ edges k 0 \ Z then 1 else 0) (fun _ => hg)]
  constructor
  · intro hs P f hf
    have h (u : Bool) : 2 * (∑ j, ((univ.image (f (u,j))).card - 1)) ≤
        ((edges k 0 \ Z) ∩ P).card := by
      refine (hs (fun j => f (u,j)) (fun j e he => hf _ e (.inl he))).trans (card_le_card ?_)
      apply inter_subset_inter Subset.rfl
      intro e he
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp he
      exact of_not_not fun hn => (mem_filter.mp hj).2 (hf (u,j) e (.inr hn))
    rw [Fintype.sum_prod_type,Fintype.sum_bool,← sum_filter,filter_mem_eq_inter,inter_comm]
    simp only [sum_const,smul_eq_mul,mul_one]
    have := h true
    have := h false
    omega
  intro ht f hf
  let P := univ.biUnion (fun j => changes g (f j))
  have h := ht P (fun i => f i.2) (by
    rintro ⟨u,j⟩ e (he|he)
    · exact hf _ _ he
    exact of_not_not fun hn => he (mem_biUnion.mpr
      ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,hn⟩⟩))
  rw [Fintype.sum_prod_type,Fintype.sum_bool,← sum_filter,filter_mem_eq_inter,inter_comm] at h
  simpa only [P,sum_const,smul_eq_mul,mul_one,two_mul] using h

theorem Shares.price [Nonempty V] (hs : Shares g k Z) (hg : Connected g univ)
    (P : Finset E) :
    2 * (∑ j, repairRank g (color (cut k j) false) P) ≤ (edges k 0 ∩ (P \ Z)).card := by
  choose f hf he using fun j => repair_rank_labels hg (color (cut k j) false) P
  have h := hs f (fun j e h => hf j e (.inl h))
  simp only [he] at h
  refine h.trans (card_le_card ?_)
  intro e he
  obtain ⟨ht,hh⟩ := mem_inter.mp he
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hh
  exact mem_inter.mpr ⟨(mem_sdiff.mp ht).1,mem_sdiff.mpr ⟨of_not_not fun hn =>
    (mem_filter.mp hj).2 (hf j e (.inr hn)),(mem_sdiff.mp ht).2⟩⟩

#print axioms Shares.iff_pack
#print axioms Shares.price

end
end RailBridge.CubicLinks
