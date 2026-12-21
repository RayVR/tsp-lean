import FourComplements

/-!
# Cut of two connected groups

An even edge set `D` connects two vertex sets `A` and `B`.
Two or more edges in `R` connect a vertex in `A` to a vertex in `B`.
If a cut `U` divides `A ∪ B`, then `D` and `R` have two or more edges in the cut.
-/

namespace RailBridge.Uniform
open Finset

private lemma mem_iff_of_joins {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {D : Finset E} {S U : Finset V}
    (hJ : Joins g D S) (hD : D ∩ border g U = ∅) {v u : V} (hv : v ∈ S) (hu : u ∈ S) :
    v ∈ U ↔ u ∈ U := by
  have hdec := hJ v hv u hu (fun w => decide (w ∈ U)) fun e he => by
    have hnot : e ∉ border g U := fun hb => by
      have : e ∈ D ∩ border g U := mem_inter.mpr ⟨(mem_inter.mp he).1, hb⟩
      simp [hD] at this
    simpa [mem_border] using hnot
  simpa using hdec

/-- Show that `D` and `R` have two or more edges in each cut that divides `A ∪ B`. -/
theorem two_cycle_cut {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (g : E → V × V) (D : Finset E) (A B : Finset V)
    (he : EvenState g D)
    (hA : Joins g D A) (hB : Joins g D B)
    (R : Finset E) (hr : 2 ≤ R.card)
    (hlinks : ∀ e ∈ R, ((g e).1 ∈ A ∧ (g e).2 ∈ B) ∨
      ((g e).1 ∈ B ∧ (g e).2 ∈ A))
    (U : Finset V) (hu : ((A ∪ B) ∩ U).Nonempty) (hu' : ¬ A ∪ B ⊆ U) :
    2 ≤ (D ∩ border g U).card + (R ∩ border g U).card := by
  by_cases hD : (D ∩ border g U).card = 0
  · have hD0 : D ∩ border g U = ∅ := card_eq_zero.mp hD
    obtain ⟨x, hx⟩ := hu
    obtain ⟨hxAB, hxU⟩ := mem_inter.mp hx
    obtain ⟨y, hyAB, hyU⟩ := not_subset.mp hu'
    have hsep : ∀ a ∈ A, ∀ b ∈ B, ¬ (a ∈ U ↔ b ∈ U) := by
      intro a ha b hb
      rcases mem_union.mp hxAB with hxA | hxB <;>
        rcases mem_union.mp hyAB with hyA | hyB
      · exact (hyU ((mem_iff_of_joins hA hD0 hxA hyA).mp hxU)).elim
      · have haU : a ∈ U := (mem_iff_of_joins hA hD0 hxA ha).mp hxU
        have hbU : b ∉ U := fun h => hyU ((mem_iff_of_joins hB hD0 hb hyB).mp h)
        simp [haU, hbU]
      · have hbU : b ∈ U := (mem_iff_of_joins hB hD0 hxB hb).mp hxU
        have haU : a ∉ U := fun h => hyU ((mem_iff_of_joins hA hD0 ha hyA).mp h)
        simp [haU, hbU]
      · exact (hyU ((mem_iff_of_joins hB hD0 hxB hyB).mp hxU)).elim
    have hsub : R ⊆ R ∩ border g U := by
      intro e heR
      refine mem_inter.mpr ⟨heR, mem_border.mpr ?_⟩
      rcases hlinks e heR with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hsep _ h1 _ h2
      · exact fun h => hsep _ h2 _ h1 h.symm
    have hR : 2 ≤ (R ∩ border g U).card := le_trans hr (card_le_card hsub)
    omega
  · obtain ⟨k, hk⟩ := even_inter_border he U
    omega

#print axioms two_cycle_cut

end RailBridge.Uniform
