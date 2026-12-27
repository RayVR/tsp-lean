import FactorSwaps.Uncross

/-!
# Disjoint layers of nested sets

Count the supersets of each member. Break ties by the index.
The multiplicity at any one vertex bounds the number of layers.
-/

namespace RailBridge.FactorSwap
open Finset

variable {V I : Type} [DecidableEq V] [Fintype I] {H : I → Finset V}

/-- A family of multiplicity at most m gives m disjoint layers, with repetitions allowed. -/
theorem Nested.layers {m : ℕ} (hn : Nested H) (he : ∀ i, (H i).Nonempty)
    (hm : ∀ v, multiplicity H v ≤ m) :
    ∃ f : I → Fin m, ∀ i j, f i = f j → i ≠ j → Disjoint (H i) (H j) := by
  classical
  let e := Fintype.equivFin I
  let S (i : I) := univ.filter fun j => H i ⊆ H j ∧ (H i = H j → e i ≤ e j)
  have self (i : I) : i ∈ S i := mem_filter.mpr ⟨mem_univ _,Subset.rfl,fun _ => le_rfl⟩
  have bound (i : I) : (S i).card ≤ m := by
    obtain ⟨v,hv⟩ := he i
    exact (card_le_card fun j hj => mem_filter.mpr
      ⟨mem_univ _,(mem_filter.mp hj).2.1 hv⟩).trans (hm v)
  let f (i : I) : Fin m := ⟨(S i).card-1,by
    have := card_pos.mpr ⟨i,self i⟩
    have := bound i
    omega⟩
  have key (i j : I) (h : j ∈ S i) (heq : f i = f j) : i = j := by
    obtain ⟨hs,hr⟩ := (mem_filter.mp h).2
    have hsub : S j ⊆ S i := by
      intro a ha
      obtain ⟨ht,hu⟩ := (mem_filter.mp ha).2
      refine mem_filter.mpr ⟨mem_univ _,hs.trans ht,fun h' => ?_⟩
      have hji : H j ⊆ H i := ht.trans h'.symm.le
      exact (hr (Subset.antisymm hs hji)).trans (hu (Subset.antisymm ht (h'.symm.le.trans hs)))
    have hs' : S j = S i := by
      have ha := card_pos.mpr ⟨i,self i⟩
      have hb := card_pos.mpr ⟨j,self j⟩
      have hc : (S i).card-1 = (S j).card-1 := congrArg Fin.val heq
      exact eq_of_subset_of_card_le hsub (by omega)
    have h' : i ∈ S j := hs'.symm ▸ self i
    obtain ⟨ht,hu⟩ := (mem_filter.mp h').2
    have hEq := Subset.antisymm hs ht
    exact e.injective (le_antisymm (hr hEq) (hu hEq.symm))
  refine ⟨f,fun i j heq hne => ?_⟩
  by_contra h
  have h₁ : H i ⊆ H j ∨ H j ⊆ H i := (hn i j).resolve_left h
  by_cases h₂ : H i = H j
  · rcases le_total (e i) (e j) with h|h
    · exact hne (key i j (mem_filter.mpr ⟨mem_univ _,h₂.le,fun _ => h⟩) heq)
    exact hne.symm (key j i (mem_filter.mpr ⟨mem_univ _,h₂.symm.le,fun _ => h⟩) heq.symm)
  rcases h₁ with h|h
  · exact hne (key i j (mem_filter.mpr ⟨mem_univ _,h,fun hh => (h₂ hh).elim⟩) heq)
  exact hne.symm (key j i (mem_filter.mpr ⟨mem_univ _,h,fun hh => (h₂ hh.symm).elim⟩) heq.symm)

#print axioms Nested.layers

end RailBridge.FactorSwap
