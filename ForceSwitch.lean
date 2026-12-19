import ThirdConnection

/-!
# A connected subset that needs a specified edge

Use a minimum cut between the ends of the specified edge.
Keep that edge and the internal edges of the cut.
-/

namespace RailBridge

open Finset

/-- Each connected set that contains a non-loop edge has a connected subset where that edge is a bridge. -/
theorem force_edge {I F : Type} [Fintype I] [DecidableEq I] [Fintype F]
    (ends : I → F × F) (A : Finset I) (ha : Connected ends A)
    (j : I) (hj : j ∈ A) (hne : (ends j).1 ≠ (ends j).2) :
    ∃ T : Finset I, T ⊆ A ∧ Connected ends T ∧
      ∀ S : Finset I, S ⊆ T → Connected ends S → j ∈ S := by
  classical
  let cuts : Finset (F → Bool) :=
    univ.filter fun g => g (ends j).1 ≠ g (ends j).2
  let cross (g : F → Bool) : Finset I :=
    A.filter fun i => g (ends i).1 ≠ g (ends i).2
  have hcuts : cuts.Nonempty := by
    refine ⟨fun x => decide (x = (ends j).1), ?_⟩
    simp [cuts, hne.symm]
  obtain ⟨g, hgmem, hmin⟩ := exists_min_image cuts (fun g => (cross g).card) hcuts
  have hgj : g (ends j).1 ≠ g (ends j).2 := (mem_filter.mp hgmem).2
  let T : Finset I := insert j (A.filter fun i => g (ends i).1 = g (ends i).2)
  refine ⟨T, ?_, ?_, ?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact hj
    · exact (mem_filter.mp hi).1
  · intro h hhT x y
    by_contra hxy
    have hhj : h (ends j).1 = h (ends j).2 := hhT j (mem_insert_self j _)
    let g' : F → Bool := fun v => xor (g v) (h v)
    have hg'mem : g' ∈ cuts := by
      simp only [cuts, mem_filter, mem_univ, true_and, g', hhj]
      intro heq
      apply hgj
      cases h1 : g (ends j).1 <;> cases h2 : g (ends j).2 <;>
        cases h3 : h (ends j).2 <;> simp_all
    have hsub : cross g' ⊆ cross g := by
      intro i hi
      rcases mem_filter.mp hi with ⟨hiA, hig'⟩
      refine mem_filter.mpr ⟨hiA, fun hig => hig' ?_⟩
      have hih : h (ends i).1 = h (ends i).2 :=
        hhT i (mem_insert_of_mem (mem_filter.mpr ⟨hiA, hig⟩))
      simp [g', hig, hih]
    have hex : ∃ i ∈ A, h (ends i).1 ≠ h (ends i).2 := by
      by_contra hall
      push_neg at hall
      exact hxy (ha h hall x y)
    obtain ⟨i, hiA, hih⟩ := hex
    have hig : g (ends i).1 ≠ g (ends i).2 := fun heq =>
      hih (hhT i (mem_insert_of_mem (mem_filter.mpr ⟨hiA, heq⟩)))
    have hig' : g' (ends i).1 = g' (ends i).2 := by
      dsimp [g']
      cases h1 : g (ends i).1 <;> cases h2 : g (ends i).2 <;>
        cases h3 : h (ends i).1 <;> cases h4 : h (ends i).2 <;> simp_all
    have hlt : (cross g').card < (cross g).card :=
      card_lt_card ((ssubset_iff_of_subset hsub).mpr
        ⟨i, mem_filter.mpr ⟨hiA, hig⟩, fun hi => (mem_filter.mp hi).2 hig'⟩)
    exact not_lt_of_ge (hmin g' hg'mem) hlt
  · intro S hST hS
    by_contra hjS
    apply hgj
    apply hS g
    intro i hiS
    rcases mem_insert.mp (hST hiS) with rfl | hi
    · exact (hjS hiS).elim
    · exact (mem_filter.mp hi).2

#print axioms force_edge

end RailBridge
