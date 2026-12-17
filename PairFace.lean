import BinaryFace
import PairLifting
import SquareFaces

/-!
Level one gives the tour hull on a fixed separated pair cycle.
-/

namespace PairFace

open Finset FractionalCuts LiftedSubtour PairCycle PairMarginals
open SelectedCutTours TSPRealTours TourHull

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The face contains each column and each adjacent-column union. -/
def cuts (r : I) (l : List I) : Finset (Finset (I × Bool)) :=
  (univ.image CombGap.column) ∪
    (arcs r l r).toFinset.image fun e => CombGap.column e.1 ∪ CombGap.column e.2

theorem column_mem_cuts (r : I) (l : List I) (i : I) :
    CombGap.column i ∈ cuts r l := by
  apply Finset.mem_union_left
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem union_mem_cuts {r : I} {l : List I} {i j : I}
    (hij : (i,j) ∈ arcs r l r) :
    CombGap.column i ∪ CombGap.column j ∈ cuts r l := by
  apply Finset.mem_union_right
  apply Finset.mem_image.mpr
  exact ⟨(i,j),by simpa using hij,rfl⟩

omit [Fintype I] [DecidableEq I] in
private theorem reroot_tour (c : (I × Bool) → (I × Bool) → ℝ)
    {w : I × Bool} {l : List (I × Bool)} (ht : IsTour w l) (a : I × Bool) :
    ∃ s, IsTour a s ∧ pathCost c a s a = pathCost c w l w := by
  rcases ht.2.2 a with h|h
  · subst a
    exact ⟨l,ht,rfl⟩
  · obtain ⟨p,q,rfl⟩ := List.append_of_mem h
    exact ⟨_,rotate_isTour w a p q ht,(rotate_cost c w a p q).symm⟩

/-- Level one and each higher level give the full tight-cycle tour hull. -/
theorem exact_projection
    (hcard : 3 ≤ Fintype.card I) (a : I × Bool)
    (r j : I) (tail : List I)
    (hcycle : IsSeparatedCycle r (j :: tail))
    {d : ℕ} (hd : 1 ≤ d) :
    BinaryFace.projection d (cuts r (j :: tail)) =
      convexHull ℝ {x ∈ points a | Tight (cuts r (j :: tail)) x} := by
  have hvertices : 3 ≤ Fintype.card (I × Bool) := by
    simp only [Fintype.card_prod,Fintype.card_bool]
    omega
  refine Set.Subset.antisymm ?_ (BinaryFace.hull_subset a d _)
  rintro x ⟨hface,m,hm,rfl⟩
  apply restrict_cuts a (mem_convexHull hvertices a hm.base.symm ?_) hface
  intro c hc
  let result := dpSolve c r (j :: tail)
  have htour : IsTour (result.anchor r) (result.tail r (j :: tail)) :=
    dpSolve_witness_isTour c r (j :: tail) hcycle.columnOrder
  have hvalue : pathCost c (result.anchor r) (result.tail r (j :: tail))
      (result.anchor r) = dpMinCost c r (j :: tail) :=
    dpSolve_witness_pathCost c r (j :: tail)
  have hcolumn : ∀ i,
      cutWeight (fun u v => m {(u,v)}) (CombGap.column i) = 2 := by
    intro i
    exact hface (CombGap.column i) (column_mem_cuts r (j :: tail) i)
      (PairLifting.column_nonempty i) (PairLifting.column_proper hcard i)
  have hpair : ∀ i k, (i,k) ∈ arcs r (j :: tail) r →
      cutWeight (fun u v => m {(u,v)})
        (CombGap.column i ∪ CombGap.column k) = 2 := by
    intro i k hik
    exact hface _ (union_mem_cuts hik)
      ((PairLifting.column_nonempty i).mono Finset.subset_union_left)
      (PairLifting.columns_union_proper hcard i k)
  have hbound : dpMinCost c r (j :: tail) ≤
      objective c (fun u v => m {(u,v)}) :=
    PairLifting.signed_one_cycle_bound (hm.mono hd) hcard c hc r j tail hcycle hcolumn hpair
  obtain ⟨s,hs,hcost⟩ := reroot_tour c htour a
  exact ⟨s,hs,by rw [hcost,hvalue]; exact hbound⟩

/-- The subtour SOS projection gives the same tour hull. -/
theorem sos_projection
    (hcard : 3 ≤ Fintype.card I) (a : I × Bool)
    (r j : I) (tail : List I)
    (hcycle : IsSeparatedCycle r (j :: tail))
    {d : ℕ} (hd : 1 ≤ d) :
    SubtourSquares.projection d (cuts r (j :: tail)) =
      convexHull ℝ {x ∈ points a | Tight (cuts r (j :: tail)) x} := by
  refine Set.Subset.antisymm ?_ (SubtourSquares.hull_subset a d _)
  rw [← exact_projection hcard a r j tail hcycle hd]
  exact SubtourSquares.projection_subset d _

#print axioms column_mem_cuts
#print axioms union_mem_cuts
#print axioms exact_projection
#print axioms sos_projection

end PairFace
