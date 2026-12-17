import SplitPrices

/-!
# Split representation of partition distances

Use one cut for each part. Each change of label contributes
one unit at each of its two labels.
-/

namespace HalfCuts
open Finset Domino CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

theorem partition_splits {J : Type} {K : J → Type}
    [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)] (s : Finset J)
    (P : (i : J) → V → K i)
    (hs : ∀ i ∈ s, Function.Surjective (P i)) (hn : ∀ i ∈ s, 2 ≤ Fintype.card (K i)) :
    ∃ L : Multiset (Finset V), (∀ S ∈ L, S.Nonempty ∧ S ≠ univ) ∧
      L.card = ∑ i ∈ s, Fintype.card (K i) ∧
      ∀ a b, lengthSum L a b = 2 * ∑ i ∈ s, step (P i) a b := by
  classical
  let I := Σ i : ↥s, K i.val
  let A (q : I) := univ.filter fun v => P q.1.val v = q.2
  let L := Multiset.map A (univ : Finset I).val
  refine ⟨L,?_,?_,?_⟩
  · intro S hS
    obtain ⟨⟨i,k⟩,_,rfl⟩ := Multiset.mem_map.mp hS
    haveI : Nontrivial (K i.val) := Fintype.one_lt_card_iff_nontrivial.mp (hn i i.property)
    obtain ⟨l,hl⟩ := exists_ne k
    obtain ⟨u,hu⟩ := hs i i.property k
    obtain ⟨v,hv⟩ := hs i i.property l
    refine ⟨⟨u,by simp [A,hu]⟩,fun he => ?_⟩
    have hh : v ∈ A ⟨i,k⟩ := he.symm ▸ mem_univ _
    exact hl (hv.symm.trans (mem_filter.mp hh).2)
  · simp only [L,Multiset.card_map,card_val,card_univ,I,Fintype.card_sigma]
    exact sum_coe_sort s (fun i => Fintype.card (K i))
  · intro a b
    unfold lengthSum L
    rw [Multiset.map_map]
    change ∑ q : (Σ i : ↥s, K i.val), across (A q) a b = _
    rw [Fintype.sum_sigma,← sum_coe_sort s (fun i => step (P i) a b),mul_sum]
    refine sum_congr rfl fun i _ => ?_
    apply (Nat.cast_inj (R := ℝ)).mp
    simp only [Nat.cast_sum,cast_across,A,Nat.cast_mul,Nat.cast_ofNat,step]
    rw [fiber_delta_sum (P i.val)]
    split <;> norm_num

#print axioms partition_splits
end
end HalfCuts
