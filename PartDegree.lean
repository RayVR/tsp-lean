import PartCutSize

/-!
# A degree cut from a partition

With a minimum number of proper tight parts, no proper union of two or more parts has a cut of size four.
-/
namespace CutParityLaw

open Finset RailBridge

noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E] {g : E → V × V} {S : Finset V}
    {P : Finpartition S}

variable (r : Fin 4 ≃ ↥(rim g S)) (P : Finpartition S)

theorem part_union_nonempty {f : P.parts → Bool} (hf : ∃ i, f i = true) :
    ((selected P f).biUnion id).Nonempty := by
  obtain ⟨i,hi⟩ := hf
  obtain ⟨x,hx⟩ := P.nonempty_of_mem_parts i.property
  exact ⟨x,mem_biUnion.mpr ⟨i,(selected_mem P f i).mpr hi,hx⟩⟩

theorem part_regular
    (hc : ∀ T : Finset V, T ⊆ S → T.Nonempty → 4 ≤ (rim g T).card)
    (hp : ∀ A ∈ P.parts, (rim g A).card = 4) :
    RegularShore (blockEdge g P) (cell P ∘ near g S ∘ r) := by
  refine ⟨block_loopless,?_,?_⟩
  · intro i f hf
    have hs : selected P f = {i.val} := by
      ext A
      by_cases hA : A ∈ P.parts
      · let j : P.parts := ⟨A,hA⟩
        exact (selected_mem P f j).trans ((hf j).trans (by simp [j,Subtype.ext_iff]))
      · have hi : A ≠ i.val := fun h => hA (h.symm ▸ i.property)
        exact iff_of_false (fun h => hA (selected_subset P f h)) (by simp [hi])
    rw [part_cut_size,hs,Finset.singleton_biUnion]
    exact hp _ i.property
  · intro f hf
    rw [part_cut_size]
    exact hc _ (selected_union_sub P f) (part_union_nonempty P hf)

theorem part_strict
    (hr : RegularShore (blockEdge g P) (cell P ∘ near g S ∘ r))
    (hm : ∀ Q : Finset (Finset V), Q ⊂ P.parts → 2 ≤ Q.card →
      (rim g (Q.biUnion id)).card ≠ 4)
    (f : P.parts → Bool) (hf : 2 ≤ (univ.filter fun i => f i = true).card)
    (hz : ∃ i, f i = false) : 4 < outlet (blockEdge g P) (cell P ∘ near g S ∘ r) f := by
  have hpos : 0 < (univ.filter fun i => f i = true).card := by omega
  obtain ⟨j,hj⟩ := card_pos.mp hpos
  refine lt_of_le_of_ne (hr.cut f ⟨j,(mem_filter.mp hj).2⟩) ?_
  obtain ⟨i,hi⟩ := hz
  have hs : selected P f ⊂ P.parts := by
    refine ⟨selected_subset P f,fun h => ?_⟩
    exact Bool.false_ne_true (hi.symm.trans ((selected_mem P f i).mp (h i.property)))
  rw [part_cut_size]
  exact (hm _ hs (by rw [selected_card]; exact hf)).symm

#print axioms part_regular
#print axioms part_strict

end
end CutParityLaw
