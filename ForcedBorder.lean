import FreeCorrection

/-!
# Connectivity from a forced odd border

An even edge set `Y` contains `R` and is a subset of `R ∪ T`.
Each nonempty proper cut with no edge of `R` has a witness cut `W`.
The witness cut has an odd number of edges in `R`.
All edges of `T` in that witness cut are in the first cut.
Then `Y` is connected.
-/

namespace RailBridge.Uniform
open Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

/-- An even edge set between `R` and `R ∪ T` is connected if the odd cut test holds. -/
theorem forced_border (R T Y : Finset E) (hr : R ⊆ Y) (hs : Y ⊆ R ∪ T)
    (he : EvenState g Y)
    (h : ∀ U : Finset V, U.Nonempty → U ≠ univ → R ∩ border g U = ∅ →
      ∃ W : Finset V, Odd (R ∩ border g W).card ∧ T ∩ border g W ⊆ border g U) :
    Connected g Y := by
  intro f hf i j
  by_contra hne
  let U : Finset V := univ.filter fun v => f v = f i
  have hneU : U.Nonempty := ⟨i, by simp [U]⟩
  have hnu : U ≠ univ := fun hU =>
    hne (mem_filter.mp (hU.symm ▸ mem_univ j : j ∈ U)).2.symm
  have hYU : ∀ e ∈ Y, e ∉ border g U := fun e heY heU =>
    (mem_border.mp heU) (by simp [U, hf e heY])
  have hR : R ∩ border g U = ∅ := by
    ext e
    exact ⟨fun he => (hYU e (hr (mem_inter.mp he).1) (mem_inter.mp he).2).elim, by simp⟩
  obtain ⟨W, hodd, hsub⟩ := h U hneU hnu hR
  have hYW : Y ∩ border g W = R ∩ border g W := by
    ext e
    refine ⟨fun heW => ?_, fun heW =>
      mem_inter.mpr ⟨hr (mem_inter.mp heW).1, (mem_inter.mp heW).2⟩⟩
    rcases mem_inter.mp heW with ⟨heY, hbW⟩
    rcases mem_union.mp (hs heY) with heR | heT
    · exact mem_inter.mpr ⟨heR, hbW⟩
    · exact absurd (hsub (mem_inter.mpr ⟨heT, hbW⟩)) (hYU e heY)
  have heven : Even (Y ∩ border g W).card := even_inter_border he W
  rw [hYW] at heven
  exact Nat.not_even_iff_odd.mpr hodd heven

#print axioms forced_border

/-- This criterion is necessary and sufficient for connectivity of all even completions. -/
theorem forced_border_iff (R T : Finset E) (hd : Disjoint R T) :
    (∀ Y : Finset E, R ⊆ Y → Y ⊆ R ∪ T → EvenState g Y → Connected g Y) ↔
      ∀ U : Finset V, U.Nonempty → U ≠ univ → R ∩ border g U = ∅ →
        ∃ W : Finset V, Odd (R ∩ border g W).card ∧ T ∩ border g W ⊆ border g U := by
  refine ⟨?_, fun h Y hr hs he => forced_border R T Y hr hs he h⟩
  intro h U hn hu hR
  by_contra hno
  have hc (W : Finset V) (hw : (T \ border g U) ∩ border g W = ∅) :
      Even (R ∩ border g W).card := by
    by_contra hodd
    refine hno ⟨W, Nat.not_even_iff_odd.mp hodd, ?_⟩
    intro e he
    by_contra hx
    have hmem := mem_inter.mpr
      ⟨mem_sdiff.mpr ⟨(mem_inter.mp he).1, hx⟩, (mem_inter.mp he).2⟩
    simp [hw] at hmem
  obtain ⟨Y, hr, hs, he⟩ :=
    free_correction R (T \ border g U) (hd.mono_right sdiff_subset) hc
  have hy := h Y hr (hs.trans (union_subset_union (Subset.refl R) sdiff_subset)) he
  obtain ⟨e, hmem⟩ := card_pos.mp (connected_border_pos hy U hn hu)
  obtain ⟨hey, heb⟩ := mem_inter.mp hmem
  rcases mem_union.mp (hs hey) with her | het
  · have hmem' : e ∈ R ∩ border g U := mem_inter.mpr ⟨her, heb⟩
    simp [hR] at hmem'
  · exact (mem_sdiff.mp het).2 heb

#print axioms forced_border_iff

end RailBridge.Uniform

/-!
## Two connected even sets from a subset of colored edges

A free edge can be red or blue.
Each cut with no free edge must have an even number of red edges.
A second test forces each color to cross each nontrivial cut.
-/

namespace RailBridge.Uniform
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V}

/-- The odd cut test applies to each color before the choice of the free edges. -/
theorem odd_cut_pair (R B : Finset E) (hd : Disjoint R B) (he : EvenState g univ)
    (hfree : ∀ U : Finset V, (R ∪ B)ᶜ ∩ border g U = ∅ → Even (R ∩ border g U).card)
    (hcuts : ∀ A ∈ ({R, B} : Finset (Finset E)), ∀ U : Finset V,
      U.Nonempty → U ≠ univ → A ∩ border g U = ∅ →
        ∃ W : Finset V, Odd (A ∩ border g W).card ∧ (R ∪ B)ᶜ ∩ border g W ⊆ border g U) :
    ∃ Y, Connected g Y ∧ EvenState g Y ∧ Connected g Yᶜ ∧ EvenState g Yᶜ := by
  have hr : Disjoint R (R ∪ B)ᶜ := disjoint_compl_right.mono_left subset_union_left
  obtain ⟨Y, hR, hY, py⟩ := free_correction R (R ∪ B)ᶜ hr hfree
  have hB : B ⊆ Yᶜ := by
    intro e eb
    refine mem_compl.mpr fun ey => ?_
    rcases mem_union.mp (hY ey) with er | et
    · exact disjoint_left.mp hd er eb
    · exact mem_compl.mp et (mem_union_right _ eb)
  have hZ : Yᶜ ⊆ B ∪ (R ∪ B)ᶜ := by
    intro e ez
    by_cases hb : e ∈ B
    · exact mem_union_left _ hb
    · exact mem_union_right _ (mem_compl.mpr fun h =>
        mem_compl.mp ez (hR ((mem_union.mp h).resolve_right hb)))
  have pz : EvenState g Yᶜ := by
    intro f
    have h := sum_add_sum_compl Y (fun e => f (g e).1 + f (g e).2)
    rw [py f, zero_add] at h
    exact h.trans (he f)
  have hb : Disjoint B (R ∪ B)ᶜ := disjoint_compl_right.mono_left subset_union_right
  exact ⟨Y, (forced_border_iff _ _ hr).mpr (hcuts R (by simp)) _ hR hY py, py,
    (forced_border_iff _ _ hb).mpr (hcuts B (by simp)) _ hB hZ pz, pz⟩

#print axioms odd_cut_pair

end RailBridge.Uniform
