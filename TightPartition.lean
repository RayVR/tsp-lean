import Mathlib.Data.Nat.Find
import Mathlib.Order.Partition.Finpartition

/-!
# Coarsest finite partitions

If all singleton parts are admissible, use a minimum number of admissible proper parts.
-/

namespace CutParityLaw

open Finset

noncomputable section

variable {V : Type} [DecidableEq V]

private def PartitionCandidate (T : Finset V → Prop) (S : Finset V)
    (P : Finset (Finset V)) : Prop :=
  P.biUnion id = S ∧
  (∀ A ∈ P, A.Nonempty ∧ T A ∧ A ⊂ S) ∧
  ((P : Set (Finset V)).PairwiseDisjoint id)

private theorem singleton_candidate (T : Finset V → Prop) (hs : ∀ v, T {v})
    (S : Finset V) (hS : 2 ≤ S.card) :
    PartitionCandidate T S (S.image fun v => {v}) := by
  refine ⟨?_,?_,?_⟩
  · ext v
    simp
  · intro A hA
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hA
    refine ⟨singleton_nonempty _,hs v,?_⟩
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨singleton_subset_iff.mpr hv,?_⟩
    intro heq
    have hc : S.card = 1 := by rw [← heq,card_singleton]
    omega
  · intro A hA B hB hne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hA
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hB
    apply disjoint_left.mpr
    intro x hxa hxb
    change x ∈ ({a} : Finset V) at hxa
    change x ∈ ({b} : Finset V) at hxb
    simp only [mem_singleton] at hxa hxb
    exact hne (singleton_inj.mpr (hxa.symm.trans hxb))

private theorem merged_candidate {T : Finset V → Prop} {S : Finset V}
    {P Q : Finset (Finset V)} (hP : PartitionCandidate T S P)
    (hQ : Q ⊂ P) (hQcard : 2 ≤ Q.card) (hT : T (Q.biUnion id)) :
    PartitionCandidate T S (insert (Q.biUnion id) (P \ Q)) := by
  let U := Q.biUnion id
  have hQP : Q ⊆ P := hQ.subset
  obtain ⟨A,hAP,hAQ⟩ := exists_of_ssubset hQ
  obtain ⟨a,haA⟩ := (hP.2.1 A hAP).1
  have hUne : U.Nonempty := by
    obtain ⟨B,hBQ⟩ := card_pos.mp (lt_of_lt_of_le (by omega) hQcard)
    obtain ⟨b,hbB⟩ := (hP.2.1 B (hQP hBQ)).1
    exact ⟨b,mem_biUnion.mpr ⟨B,hBQ,hbB⟩⟩
  have hUS : U ⊆ S := by
    intro v hv
    obtain ⟨B,hBQ,hvB⟩ := mem_biUnion.mp hv
    rw [← hP.1]
    exact mem_biUnion.mpr ⟨B,hQP hBQ,hvB⟩
  have hAU : Disjoint A U := by
    apply disjoint_left.mpr
    intro v hvA hvU
    obtain ⟨B,hBQ,hvB⟩ := mem_biUnion.mp hvU
    have hBA : B ≠ A := fun heq => hAQ (heq ▸ hBQ)
    exact disjoint_left.mp (hP.2.2 (hQP hBQ) hAP hBA) hvB hvA
  have hUproper : U ⊂ S := by
    apply Finset.ssubset_iff_of_subset hUS |>.mpr
    exact ⟨a,by rw [← hP.1]; exact mem_biUnion.mpr ⟨A,hAP,haA⟩,
      fun haU => disjoint_left.mp hAU haA haU⟩
  refine ⟨?_,?_,?_⟩
  · ext v
    simp only [mem_biUnion,mem_insert,mem_sdiff,id_eq]
    constructor
    · rintro ⟨B,(rfl | ⟨hBP,hBQ'⟩),hvB⟩
      · exact hUS hvB
      · rw [← hP.1]
        exact mem_biUnion.mpr ⟨B,hBP,hvB⟩
    · intro hvS
      rw [← hP.1] at hvS
      obtain ⟨B,hBP,hvB⟩ := mem_biUnion.mp hvS
      by_cases hBQ' : B ∈ Q
      · exact ⟨U,Or.inl rfl,mem_biUnion.mpr ⟨B,hBQ',hvB⟩⟩
      · exact ⟨B,Or.inr ⟨hBP,hBQ'⟩,hvB⟩
  · intro B hB
    rcases mem_insert.mp hB with rfl | hB
    · exact ⟨hUne,hT,hUproper⟩
    · exact hP.2.1 B (mem_sdiff.mp hB).1
  · intro B hB C hC hBC
    simp only [coe_insert,Set.mem_insert_iff] at hB hC
    rcases hB with hBU | hB
    · subst B
      rcases hC with hCU | hC
      · exact (hBC hCU.symm).elim
      · apply disjoint_left.mpr
        intro v hvU hvC
        obtain ⟨D,hDQ,hvD⟩ := mem_biUnion.mp hvU
        have hDC : D ≠ C := fun heq => (mem_sdiff.mp hC).2 (heq ▸ hDQ)
        exact disjoint_left.mp (hP.2.2 (hQP hDQ) (mem_sdiff.mp hC).1 hDC) hvD hvC
    · rcases hC with hCU | hC
      · subst C
        apply Disjoint.symm
        apply disjoint_left.mpr
        intro v hvU hvB
        obtain ⟨D,hDQ,hvD⟩ := mem_biUnion.mp hvU
        have hDB : D ≠ B := fun heq => (mem_sdiff.mp hB).2 (heq ▸ hDQ)
        exact disjoint_left.mp (hP.2.2 (hQP hDQ) (mem_sdiff.mp hB).1 hDB) hvD hvB
      · exact hP.2.2 (mem_sdiff.mp hB).1 (mem_sdiff.mp hC).1 hBC

/-- A coarsest admissible partition permits no admissible proper merge. -/
theorem coarsest_partition (T : Finset V → Prop) (hs : ∀ v, T {v})
    (S : Finset V) (hS : 2 ≤ S.card) :
    ∃ P : Finset (Finset V), P.biUnion id = S ∧
      (∀ A ∈ P, A.Nonempty ∧ T A ∧ A ⊂ S) ∧
      ((P : Set (Finset V)).PairwiseDisjoint id) ∧
      ∀ Q : Finset (Finset V), Q ⊂ P → 2 ≤ Q.card → ¬ T (Q.biUnion id) := by
  classical
  let Good (n : ℕ) := ∃ P : Finset (Finset V), P.card = n ∧ PartitionCandidate T S P
  have hex : ∃ n, Good n :=
    ⟨(S.image fun v => {v}).card,_,rfl,singleton_candidate T hs S hS⟩
  let n := Nat.find hex
  obtain ⟨P,hcard,hP⟩ := Nat.find_spec hex
  refine ⟨P,hP.1,hP.2.1,hP.2.2,?_⟩
  intro Q hQ hQcard hT
  let R := insert (Q.biUnion id) (P \ Q)
  have hR : PartitionCandidate T S R := merged_candidate hP hQ hQcard hT
  have hRcard : R.card < P.card := by
    have hQPcard := card_lt_card hQ
    calc
      R.card ≤ (P \ Q).card + 1 := card_insert_le _ _
      _ = P.card - Q.card + 1 := by rw [card_sdiff hQ.subset]
      _ < P.card := by omega
  have hbefore := Nat.find_min' hex ⟨R,rfl,hR⟩
  rw [hcard] at hRcard
  exact (not_lt_of_ge hbefore hRcard)

#print axioms coarsest_partition

end
end CutParityLaw
