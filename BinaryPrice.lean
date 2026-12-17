import SignedPenalty
import SquareFaces
import TreeOrder

/-!
One finite price enforces each proper cut of a full binary hierarchy.
At level two, the signed and subtour SOS optima equal the compatible tour optimum.
-/

namespace BinaryPrice

open Finset FractionalCuts LiftedSubtour TourHull TSPRealTours
open CutObjectives SelectedCutTours TreeBalance TreeBalance.BinTree

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Remove the empty and full sides from a binary hierarchy. -/
def cuts (T : BinTree V) : Finset (Finset V) :=
  T.sides.filter fun A => A.Nonempty ∧ A ≠ univ

theorem cuts_proper (T : BinTree V) :
    ∀ A ∈ cuts T, A.Nonempty ∧ A ≠ univ := by
  intro A hA
  exact (mem_filter.mp hA).2

private theorem tight_cuts_iff_sides {T : BinTree V} {x : V → V → ℝ} :
    Tight (cuts T) x ↔ Tight T.sides x := by
  constructor
  · intro h A hA hne hproper
    exact h A (mem_filter.mpr ⟨hA,hne,hproper⟩) hne hproper
  · intro h A hA hne hproper
    exact h A (mem_filter.mp hA).1 hne hproper

omit [DecidableEq V] in
private theorem objective_combo (c x y : V → V → ℝ) (a b : ℝ) :
    objective c (a • x + b • y) =
      a * objective c x + b * objective c y := by
  unfold objective
  have hterm (u v : V) : c u v * (a * x u v + b * y u v) =
      a * (c u v * x u v) + b * (c u v * y u v) := by ring
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hterm,
    sum_add_distrib,← mul_sum]
  ring

omit [DecidableEq V] in
private theorem lower_convex (c : V → V → ℝ) (v : ℝ) :
    Convex ℝ {x : V → V → ℝ | v ≤ objective c x} := by
  intro x hx y hy a b ha hb hab
  change v ≤ objective c x at hx
  change v ≤ objective c y at hy
  change v ≤ objective c (a • x + b • y)
  rw [objective_combo]
  have hax := mul_le_mul_of_nonneg_left hx ha
  have hby := mul_le_mul_of_nonneg_left hy hb
  calc
    v = a * v + b * v := by rw [← add_mul,hab,one_mul]
    _ ≤ a * objective c x + b * objective c y := add_le_add hax hby

/-- A full binary hierarchy has a tour point that is tight on all proper sides. -/
theorem exists_compatible_point (hn : 3 ≤ Fintype.card V)
    (T : BinTree V) (hT : T.DisjointSubtrees) (hu : T.leaves = univ) :
    ∃ r x, x ∈ points r ∧ Tight (cuts T) x := by
  obtain ⟨r,l,htour,hcross⟩ := exists_tour_crossing_two T hT hu
  obtain ⟨x,hx,ho⟩ := mem_of_tour hn htour
  have hcut (A : Finset V) :
      cutWeight x A = (crossing (fun z => decide (z ∈ A)) r l r : ℝ) := by
    rw [← objective_delta hx.1.symm,ho _ (delta_symm A),
      TourDecomposition.crossing_eq_pathCost]
    rfl
  refine ⟨r,x,hx,?_⟩
  intro A hA hne hproper
  have hside := (mem_filter.mp hA).1
  rw [BinTree.sides,mem_union] at hside
  rcases hside with hsub | hcomp
  · rw [hcut]
    exact_mod_cast hcross A hsub hproper
  · obtain ⟨P,hP,rfl⟩ := mem_image.mp hcomp
    rw [cutWeight_compl hx.1.symm,hcut]
    have hpne : P ≠ univ := by
      intro hPuniv
      subst P
      simp at hne
    have hc := hcross P hP hpne
    exact_mod_cast hc

private theorem exists_face_min (hn : 3 ≤ Fintype.card V)
    (T : BinTree V) (hT : T.DisjointSubtrees) (hu : T.leaves = univ)
    (c : V → V → ℝ) :
    ∃ r v x, x ∈ points r ∧ Tight (cuts T) x ∧ objective c x = v ∧
      ∀ y ∈ points r, Tight (cuts T) y → v ≤ objective c y := by
  obtain ⟨r,x,hx,htight⟩ := exists_compatible_point hn T hT hu
  let S : Finset (V → V → ℝ) :=
    (points_finite r).toFinset.filter (Tight (cuts T))
  have hxS : x ∈ S := by
    exact mem_filter.mpr ⟨(points_finite r).mem_toFinset.mpr hx,htight⟩
  have hS : S.Nonempty := ⟨x,hxS⟩
  let values : Finset ℝ := S.image (objective c)
  have hvalues : values.Nonempty := hS.image _
  let v := values.min' hvalues
  have hv : v ∈ values := min'_mem values hvalues
  obtain ⟨z,hzS,hzv⟩ := mem_image.mp hv
  have hz := mem_filter.mp hzS
  refine ⟨r,v,z,(points_finite r).mem_toFinset.mp hz.1,hz.2,hzv,?_⟩
  intro y hy hytight
  apply min'_le
  exact mem_image.mpr ⟨y,mem_filter.mpr
    ⟨(points_finite r).mem_toFinset.mpr hy,hytight⟩,rfl⟩

private theorem face_lower (hn : 3 ≤ Fintype.card V) (r : V)
    (T : BinTree V) (hT : T.DisjointSubtrees) (hu : T.leaves = univ)
    (c : V → V → ℝ) (v : ℝ)
    (hmin : ∀ y ∈ points r, Tight (cuts T) y → v ≤ objective c y)
    {m : Finset (V × V) → ℝ} (hm : Signed 2 m)
    (htight : Tight (cuts T) (fun i j => m {(i,j)})) :
    v ≤ objective c (fun i j => m {(i,j)}) := by
  let x := fun i j => m {(i,j)}
  have hx : x ∈ BinaryFace.projection 2 T.sides :=
    ⟨tight_cuts_iff_sides.mp htight,m,hm,rfl⟩
  rw [BinaryFace.exact_projection hn r T hT hu le_rfl] at hx
  exact convexHull_min (fun y hy => hmin y hy.1
    (tight_cuts_iff_sides.mpr hy.2)) (lower_convex c v) hx

/-- A finite price gives the compatible tour value at signed level two and moment order three.
At equality, each proper binary side has weight two. -/
theorem priced_exactness (hn : 3 ≤ Fintype.card V)
    (T : BinTree V) (hT : T.DisjointSubtrees) (hu : T.leaves = univ)
    (c : V → V → ℝ) (hc : ∀ u v, c u v = c v u) :
    ∃ (r : V) (v L : ℝ),
      0 < L ∧
      (∃ x, x ∈ points r ∧ Tight (cuts T) x ∧ objective c x = v) ∧
      (∀ x ∈ points r, Tight (cuts T) x → v ≤ objective c x) ∧
      (∃ l, IsTour r l ∧ pathCost c r l r = v ∧
        ∀ A ∈ cuts T, crossing (fun z => decide (z ∈ A)) r l r = 2) ∧
      ∀ P : ℝ, L ≤ P →
        (∀ m : Finset (V × V) → ℝ, Signed 2 m →
          let x := fun i j => m {(i,j)}
          v + 2 * P * (cuts T).card ≤
              objective c x + P * (∑ A ∈ cuts T, cutWeight x A) ∧
            (objective c x + P * (∑ A ∈ cuts T, cutWeight x A) =
                v + 2 * P * (cuts T).card → Tight (cuts T) x)) ∧
        (∀ m : Finset (V × V) → ℝ, SubtourSquares.SubtourSOS 2 m →
          let x := fun i j => m {(i,j)}
          v + 2 * P * (cuts T).card ≤
              objective c x + P * (∑ A ∈ cuts T, cutWeight x A) ∧
            (objective c x + P * (∑ A ∈ cuts T, cutWeight x A) =
                v + 2 * P * (cuts T).card → Tight (cuts T) x)) ∧
        (∃ m : Finset (V × V) → ℝ, Signed 2 m ∧
          objective c (fun i j => m {(i,j)}) +
              P * (∑ A ∈ cuts T, cutWeight (fun i j => m {(i,j)}) A) =
            v + 2 * P * (cuts T).card) ∧
        ∃ m : Finset (V × V) → ℝ, SubtourSquares.SubtourSOS 2 m ∧
          objective c (fun i j => m {(i,j)}) +
              P * (∑ A ∈ cuts T, cutWeight (fun i j => m {(i,j)}) A) =
            v + 2 * P * (cuts T).card := by
  obtain ⟨r,v,x,hx,htight,hxvalue,hmin⟩ := exists_face_min hn T hT hu c
  have hp := cuts_proper T
  obtain ⟨L,hL,hprice⟩ := SignedPenalty.price 2 (cuts T) c v hp
    (fun m hm hface => face_lower hn r T hT hu c v hmin hm hface)
  have htour : ∃ l, IsTour r l ∧ pathCost c r l r = v ∧
      ∀ A ∈ cuts T, crossing (fun z => decide (z ∈ A)) r l r = 2 := by
    obtain ⟨l,hl,ho⟩ := hx.2.2
    refine ⟨l,hl,?_,?_⟩
    · rw [← ho c hc,hxvalue]
    · intro A hA
      have hcut := htight A hA (hp A hA).1 (hp A hA).2
      have heq : cutWeight x A =
          (crossing (fun z => decide (z ∈ A)) r l r : ℝ) := by
        rw [← objective_delta hx.1.symm,ho _ (delta_symm A),
          TourDecomposition.crossing_eq_pathCost]
        rfl
      rw [heq] at hcut
      exact_mod_cast hcut
  have hsum : (∑ A ∈ cuts T, cutWeight x A) = 2 * (cuts T).card := by
    calc
      _ = ∑ _A ∈ cuts T, (2 : ℝ) :=
        sum_congr rfl fun A hA => htight A hA (hp A hA).1 (hp A hA).2
      _ = _ := by simp [mul_comm]
  have hsigned : ∃ m : Finset (V × V) → ℝ, Signed 2 m ∧
      x = fun i j => m {(i,j)} := by
    have hmem : x ∈ BinaryFace.projection 2 (cuts T) :=
      BinaryFace.hull_subset r 2 (cuts T)
        (subset_convexHull ℝ _ ⟨hx,htight⟩)
    exact hmem.2
  have hsos : ∃ m : Finset (V × V) → ℝ,
      SubtourSquares.SubtourSOS 2 m ∧ x = fun i j => m {(i,j)} := by
    have hmem : x ∈ SubtourSquares.projection 2 (cuts T) :=
      SubtourSquares.hull_subset r 2 (cuts T)
        (subset_convexHull ℝ _ ⟨hx,htight⟩)
    exact hmem.2
  refine ⟨r,v,L,hL,⟨x,hx,htight,hxvalue⟩,hmin,htour,?_⟩
  intro P hP
  refine ⟨hprice P hP,?_,?_,?_⟩
  · intro m hm
    exact hprice P hP m hm.signed
  · obtain ⟨m,hm,heq⟩ := hsigned
    refine ⟨m,hm,?_⟩
    rw [← heq,hxvalue,hsum]
    ring
  · obtain ⟨m,hm,heq⟩ := hsos
    refine ⟨m,hm,?_⟩
    rw [← heq,hxvalue,hsum]
    ring

#print axioms exists_compatible_point
#print axioms priced_exactness

end
end BinaryPrice
