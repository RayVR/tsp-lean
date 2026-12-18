import BranchCount

/-!
# Root changes for laminar splits

Complement each shore that contains the new root. This operation preserves all split data.
-/

namespace HalfCuts

open Finset

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem reroot_pair (w : V) (A C : Finset V)
    (h : Disjoint A C ∨ A ⊆ C ∨ C ⊆ A) :
    let f := fun S : Finset V => if w ∈ S then Sᶜ else S
    Disjoint (f A) (f C) ∨ f A ⊆ f C ∨ f C ⊆ f A := by
  intro f
  by_cases hwA : w ∈ A <;> by_cases hwC : w ∈ C
  · simp only [f, if_pos hwA, if_pos hwC]
    rcases h with h | h | h
    · exact (disjoint_left.mp h hwA hwC).elim
    · exact Or.inr (Or.inr (compl_subset_compl.mpr h))
    · exact Or.inr (Or.inl (compl_subset_compl.mpr h))
  · simp only [f, if_pos hwA, if_neg hwC]
    rcases h with h | h | h
    · exact Or.inr (Or.inr fun x hx => mem_compl.mpr fun hxA =>
        disjoint_left.mp h hxA hx)
    · exact (hwC (h hwA)).elim
    · exact Or.inl (disjoint_left.mpr fun x hxA hxC =>
        mem_compl.mp hxA (h hxC))
  · simp only [f, if_neg hwA, if_pos hwC]
    rcases h with h | h | h
    · exact Or.inr (Or.inl fun x hx => mem_compl.mpr fun hxC =>
        disjoint_left.mp h hx hxC)
    · exact Or.inl (disjoint_left.mpr fun x hxA hxC =>
        mem_compl.mp hxC (h hxA))
    · exact (hwA (h hwC)).elim
  · simpa only [f, if_neg hwA, if_neg hwC] using h

/-- A change of root preserves the split lengths, sides, and terminal sides. -/
theorem reroot_levels {L : Multiset (Finset V)} {r : V}
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (hl : ∀ A ∈ L, ∀ C ∈ L, Disjoint A C ∨ A ⊆ C ∨ C ⊆ A)
    (w : V) :
    ∃ L' : Multiset (Finset V),
      L'.card = L.card ∧
      lengthSum L' = lengthSum L ∧
      splitSides L' = splitSides L ∧
      terminalSides L' = terminalSides L ∧
      (∀ S ∈ L', large S ∧ w ∉ S) ∧
      ∀ A ∈ L', ∀ C ∈ L', Disjoint A C ∨ A ⊆ C ∨ C ⊆ A := by
  let f := fun S : Finset V => if w ∈ S then Sᶜ else S
  let L' := L.map f
  have hroot : ∀ S ∈ L', large S ∧ w ∉ S := by
    intro S hS
    obtain ⟨T, hTL, rfl⟩ := Multiset.mem_map.mp hS
    have hlarge := (hm T hTL).1
    by_cases hwT : w ∈ T
    · simp only [f, if_pos hwT]
      exact ⟨⟨hlarge.2, by simpa using hlarge.1⟩, by simpa using hwT⟩
    · simpa only [f, if_neg hwT] using ⟨hlarge, hwT⟩
  have hlam : ∀ A ∈ L', ∀ C ∈ L', Disjoint A C ∨ A ⊆ C ∨ C ⊆ A := by
    intro A hA C hC
    obtain ⟨S, hSL, rfl⟩ := Multiset.mem_map.mp hA
    obtain ⟨T, hTL, rfl⟩ := Multiset.mem_map.mp hC
    exact reroot_pair w S T (hl S hSL T hTL)
  have hlen : lengthSum L' = lengthSum L := by
    funext a b
    unfold L' lengthSum
    rw [Multiset.map_map]
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro S _
    by_cases hwS : w ∈ S <;> simp [f, hwS, across_compl]
  have hsides : splitSides L' = splitSides L := by
    ext A
    change A ∈ splitSides (L.map f) ↔ A ∈ splitSides L
    simp only [splitSides, mem_union, Multiset.mem_toFinset, Multiset.mem_map,
      mem_image]
    constructor
    · rintro (⟨S, hSL, hSA⟩ | ⟨C, ⟨S, hSL, rfl⟩, hCA⟩)
      · by_cases hwS : w ∈ S
        · right
          exact ⟨S, hSL, by simpa [f, hwS] using hSA⟩
        · left
          have hEq : S = A := by simpa [f, hwS] using hSA
          exact hEq ▸ hSL
      · by_cases hwS : w ∈ S
        · left
          have hAS : A = S := by simpa [f, hwS] using hCA.symm
          exact hAS.symm ▸ hSL
        · right
          exact ⟨S, hSL, by simpa [f, hwS] using hCA⟩
    · rintro (hAL | ⟨S, hSL, rfl⟩)
      · have hAL' : A ∈ L := hAL
        by_cases hwA : w ∈ A
        · right
          refine ⟨Aᶜ, ?_, by simp⟩
          exact ⟨A, hAL', by simp [f, hwA]⟩
        · left
          exact ⟨A, hAL', by simp [f, hwA]⟩
      · have hSL' : S ∈ L := hSL
        by_cases hwS : w ∈ S
        · left
          exact ⟨S, hSL', by simp [f, hwS]⟩
        · right
          refine ⟨S, ?_, rfl⟩
          exact ⟨S, hSL', by simp [f, hwS]⟩
  have hterminal : terminalSides L' = terminalSides L := by
    ext A
    simp only [mem_terminalSides, terminalSide]
    rw [hsides, hlen]
  exact ⟨L', Multiset.card_map _ _, hlen, hsides, hterminal, hroot, hlam⟩

#print axioms reroot_levels

end

end HalfCuts
