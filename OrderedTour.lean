import OrderedSplit
import TourPermutation

/-!
The cyclic successor relation from an injective key is an actual directed tour.
-/

namespace OrderedCycle

open Finset Localizing PathSplitSquares SelectedCutTours TSPRealTours

noncomputable section

variable {Ω V K : Type*} [Fintype V] [LinearOrder V] [LinearOrder K]

private def fullDegree (Ω : Type*) : DegreeSystem Ω where
  space := fun _ => ⊤
  mono := fun _ _ _ _ _ => trivial
  const_mem := fun _ => trivial
  mul_mem := fun _ _ => trivial

private def evalUnit : (Unit → ℝ) →ₗ[ℝ] ℝ where
  toFun := fun z => z ()
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

private def edgeSet (f : Ω → V → K) (ω : Ω) : Finset (V × V) :=
  by classical exact univ.filter fun e => next (f ω) e.1 e.2

private theorem edgeSet_connected (hcard : 2 ≤ Fintype.card V)
    (f : Ω → V → K) (hf : Function.Injective (f ω)) :
    ∀ s : V → Bool, (∀ e ∈ edgeSet f ω, s e.1 = s e.2) → ∀ i j, s i = s j := by
  intro s hs i j
  by_cases hij : s i = s j
  · exact hij
  by_cases hthree : 3 ≤ Fintype.card V
  · let F : Unit → V → K := fun _ => f ω
    have hF : ∀ z, Function.Injective (F z) := fun _ => hf
    have hfeasible : StandardSOS.Feasible 1
        (PathSplitLift.moments 1 evalUnit (x F)) := by
      apply feasible hthree F hF 1 1 (by omega) (fullDegree Unit) evalUnit
      · rfl
      · intro z _
        change 0 ≤ z () ^ 2
        exact sq_nonneg _
      · intro _ _
        exact Submodule.mem_top
      · intro _ _ _ _ _
        exact Submodule.mem_top
    have hnonneg := psd_nonneg (hfeasible.subtour_psd s ⟨i, j, hij⟩)
      (S := ∅) (by simp)
    have hsum : ∑ e ∈ StandardSOS.cutEdges s,
        PathSplitLift.moments 1 evalUnit (x F) {e} = 0 := by
      apply sum_eq_zero
      intro e he
      have hcut : s e.1.1 ≠ s e.1.2 := by
        simpa [StandardSOS.cutEdges] using he
      have hforward : ¬next (f ω) e.1.1 e.1.2 := by
        intro hn
        exact hcut (hs (e.1.1, e.1.2) (by simp [edgeSet, hn]))
      have hreverse : ¬next (f ω) e.1.2 e.1.1 := by
        intro hn
        exact hcut (hs (e.1.2, e.1.1) (by simp [edgeSet, hn])).symm
      simp [PathSplitLift.moments, PathSplitLift.monomial, PathSplitLift.edgeValue,
        evalUnit, F, x, hforward, hreverse]
    have hfalse : 0 ≤ (-2 : ℝ) := by
      simpa [StandardSOS.subtourResidual, linearResidual, hfeasible.normalized, hsum]
        using hnonneg
    norm_num at hfalse
  · have htwo : Fintype.card V = 2 := by omega
    have hijVertex : i ≠ j := fun h => hij (congrArg s h)
    obtain ⟨v, hv⟩ := exists_next hcard (f ω) i
    have hvj : v = j := by
      have hcard' : Nat.card V = 2 := by simpa [Nat.card_eq_fintype_card] using htwo
      obtain ⟨q, hqi, hq⟩ := (Nat.card_eq_two_iff' i).mp hcard'
      exact (hq v hv.1.symm).trans (hq j hijVertex.symm).symm
    subst v
    exact hs (i, j) (by simp [edgeSet, hv])

/-- The cyclic successor edges form a tour from each start vertex. -/
theorem exists_tour (hcard : 2 ≤ Fintype.card V)
    (f : Ω → V → K) (hf : Function.Injective (f ω)) (a : V) :
    ∃ l : List V, IsTour a l ∧
      (∀ u v, (u, v) ∈ arcs a l a ↔ next (f ω) u v) := by
  let G := edgeSet f ω
  have hfst : Set.InjOn Prod.fst (↑G : Set (V × V)) := by
    rintro ⟨u, v⟩ huv ⟨u', v'⟩ huv' hu
    have hn : next (f ω) u v := by simpa [G, edgeSet] using huv
    have hn' : next (f ω) u' v' := by simpa [G, edgeSet] using huv'
    simp only [Prod.fst] at hu
    subst u'
    exact Prod.ext rfl (next_unique (f ω) hf hn hn')
  have hsnd : Set.InjOn Prod.snd (↑G : Set (V × V)) := by
    rintro ⟨u, v⟩ huv ⟨u', v'⟩ huv' hv
    have hn : next (f ω) u v := by simpa [G, edgeSet] using huv
    have hn' : next (f ω) u' v' := by simpa [G, edgeSet] using huv'
    simp only [Prod.snd] at hv
    subst v'
    exact Prod.ext (prev_unique (f ω) hf hn hn') rfl
  have hfstImage : G.image Prod.fst = univ := by
    apply Finset.eq_univ_of_forall
    intro u
    obtain ⟨v, hv⟩ := exists_next hcard (f ω) u
    exact mem_image.mpr ⟨(u, v), by simp [G, edgeSet, hv], rfl⟩
  have hsndImage : G.image Prod.snd = univ := by
    apply Finset.eq_univ_of_forall
    intro v
    obtain ⟨u, hu⟩ := exists_prev hcard (f ω) v
    exact mem_image.mpr ⟨(u, v), by simp [G, edgeSet, hu], rfl⟩
  obtain ⟨l, htour, harcs⟩ := TourDecomposition.exists_isTour_of_arcFinset G
    hfst hsnd hfstImage hsndImage (edgeSet_connected hcard f hf) a
  refine ⟨l, htour, ?_⟩
  intro u v
  rw [← List.mem_toFinset]
  rw [harcs]
  simp [G, edgeSet]

/-- The cost of the ordered tour equals its directed incidence objective. -/
theorem exists_tour_cost (hcard : 2 ≤ Fintype.card V)
    (f : Ω → V → K) (hf : Function.Injective (f ω)) (a : V) :
    ∃ l : List V, IsTour a l ∧
      ∀ c : V → V → ℝ,
        pathCost c a l a = ∑ u, ∑ v, c u v * x f u v ω := by
  classical
  obtain ⟨l, htour, harcs⟩ := exists_tour hcard f hf a
  refine ⟨l, htour, ?_⟩
  intro c
  rw [← TourDecomposition.sum_arcs_eq_pathCost c a l htour]
  have hset : (arcs a l a).toFinset = edgeSet f ω := by
    ext e
    rw [List.mem_toFinset]
    rw [harcs e.1 e.2]
    simp [edgeSet]
  calc
    (∑ e ∈ (arcs a l a).toFinset, c e.1 e.2) =
        ∑ e ∈ edgeSet f ω, c e.1 e.2 := by rw [hset]
    _ = ∑ u, ∑ v, c u v * x f u v ω := by
      calc
        (∑ e ∈ edgeSet f ω, c e.1 e.2) =
            ∑ e : V × V, if next (f ω) e.1 e.2 then c e.1 e.2 else 0 := by
              unfold edgeSet
              rw [sum_filter]
        _ = ∑ u, ∑ v, c u v * x f u v ω := by
          rw [Fintype.sum_prod_type]
          simp [x]

#print axioms exists_tour
#print axioms exists_tour_cost

end

end OrderedCycle
