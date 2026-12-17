import BinaryFace
import PairFace
import PairLifting
import PrismRank

/-!
Level one is not exact for a flat node with five two-city parts.
The forest moment gives a signed witness at the Held--Karp value.
No cyclic refinement can keep all adjacent two-part unions tight.
-/

namespace BinaryOne

open Finset FractionalCuts LiftedSubtour PairCycle PairMarginals
open PrismForest SelectedCutTours TourHull TSPRealTours

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Two Boolean states have mass one half when they differ. -/
def anti (a b : Bool) : ℝ :=
  if a ≠ b then 1 / 2 else 0

/-- Each anti-correlated pair has equal one-state marginals. -/
theorem anti_marginal (a : Bool) : ∑ b : Bool, anti a b = 1 / 2 := by
  cases a <;> norm_num [anti,Fintype.sum_bool]

/-- Three pairwise anti-correlated Boolean marginals have no nonnegative joint table.
Thus pairwise consistency alone does not give a trivalent-node gluing theorem. -/
theorem no_anti_joint :
    ¬ ∃ μ : Bool → Bool → Bool → ℝ,
      (∀ a b c, 0 ≤ μ a b c) ∧
      (∀ a b, ∑ c : Bool, μ a b c = anti a b) ∧
      (∀ a c, ∑ b : Bool, μ a b c = anti a c) ∧
      (∀ b c, ∑ a : Bool, μ a b c = anti b c) := by
  rintro ⟨μ,hn,hxy,hxz,hyz⟩
  have hxyEq (a c : Bool) : μ a a c = 0 := by
    have he := hxy a a
    cases a <;> cases c <;>
      simp only [Fintype.sum_bool,anti,ne_eq,not_true_eq_false,if_false] at he ⊢ <;>
      linarith [hn false false false,hn false false true,
        hn true true false,hn true true true]
  have hxzEq (a b : Bool) : μ a b a = 0 := by
    have he := hxz a a
    cases a <;> cases b <;>
      simp only [Fintype.sum_bool,anti,ne_eq,not_true_eq_false,if_false] at he ⊢ <;>
      linarith [hn false false false,hn false true false,
        hn true false true,hn true true true]
  have hyzEq (a b : Bool) : μ a b b = 0 := by
    have he := hyz b b
    cases a <;> cases b <;>
      simp only [Fintype.sum_bool,anti,ne_eq,not_true_eq_false,if_false] at he ⊢ <;>
      linarith [hn false false false,hn true false false,
        hn false true true,hn true true true]
  have hmass := hxy false true
  norm_num [Fintype.sum_bool,anti,hxzEq,hyzEq] at hmass

/-- The flat family contains one two-city column for each index. -/
def columnCuts : Finset (Finset (I × Bool)) :=
  univ.image CombGap.column

/-- The forest moment projection is tight on each flat column. -/
theorem moment_tight_columns [Nontrivial I] {d : ℕ}
    (hsize : 2*d + 3 ≤ Fintype.card I) :
    Tight (columnCuts (I := I))
      (fun u v : I × Bool => moment {(u,v)}) := by
  intro A hA _ _
  obtain ⟨i,_,rfl⟩ := mem_image.mp hA
  exact moment_column_cuts hsize i

/-- Five columns give a level-one point on the flat tight face. -/
theorem five_flat_member :
    (fun u v : Fin 5 × Bool => moment {(u,v)}) ∈
      BinaryFace.projection 1 (columnCuts (I := Fin 5)) := by
  have hsize : 2*1 + 3 ≤ Fintype.card (Fin 5) := by norm_num
  exact ⟨moment_tight_columns hsize,moment,(signed_optimum hsize).1,rfl⟩

private theorem convex_objective_lower (r : Fin 5 × Bool) :
    convexHull ℝ (points r) ⊆
      {x | 21 ≤ objective CombGap.cost x} := by
  apply convexHull_min
  · intro x hx
    obtain ⟨l,hl,ho⟩ := hx.2.2
    change 21 ≤ objective CombGap.cost x
    rw [ho CombGap.cost CombGap.symm]
    have h := CombGap.tour_lower ⟨2,by norm_num⟩ hl
    norm_num at h
    exact h
  · intro x hx y hy a b ha hb hab
    change 21 ≤ objective CombGap.cost (a • x + b • y)
    have he : objective CombGap.cost (a • x + b • y) =
        a * objective CombGap.cost x + b * objective CombGap.cost y := by
      unfold objective
      have hterm (u v : Fin 5 × Bool) :
          CombGap.cost u v * (a * x u v + b * y u v) =
            a * (CombGap.cost u v * x u v) +
              b * (CombGap.cost u v * y u v) := by ring
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hterm,
        Finset.sum_add_distrib,← Finset.mul_sum]
      ring
    rw [he]
    have hax := mul_le_mul_of_nonneg_left hx ha
    have hby := mul_le_mul_of_nonneg_left hy hb
    nlinarith

/-- The tour hull excludes the five-column level-one point. -/
theorem five_flat_not_tour_hull (r : Fin 5 × Bool) :
    (fun u v : Fin 5 × Bool => moment {(u,v)}) ∉
      convexHull ℝ {x ∈ points r | Tight (columnCuts (I := Fin 5)) x} := by
  intro hh
  have hall : (fun u v : Fin 5 × Bool => moment {(u,v)}) ∈
      convexHull ℝ (points r) :=
    convexHull_mono (fun _ h => h.1) hh
  have hlower := convex_objective_lower r hall
  change 21 ≤ objective CombGap.cost
    (fun u v : Fin 5 × Bool => moment {(u,v)}) at hlower
  have hsize : 2*1 + 3 ≤ Fintype.card (Fin 5) := by norm_num
  have hvalue := (signed_optimum (I := Fin 5) hsize).2
  norm_num at hvalue
  linarith

/-- Thus level one is not exact on the flat five-column face. -/
theorem five_flat_strict (r : Fin 5 × Bool) :
    BinaryFace.projection 1 (columnCuts (I := Fin 5)) ≠
      convexHull ℝ {x ∈ points r | Tight (columnCuts (I := Fin 5)) x} := by
  intro he
  apply five_flat_not_tour_hull r
  rw [← he]
  exact five_flat_member

/-- On an odd forest witness, each supplied column cycle has a loose link.
This blocks a direct cyclic refinement of the flat obstruction. -/
theorem cycle_pair_obstruction [Nontrivial I]
    (hodd : Odd (Fintype.card I)) (hsize : 5 ≤ Fintype.card I)
    (r j : I) (tail : List I)
    (hcycle : IsSeparatedCycle r (j :: tail)) :
    ∃ i k, (i,k) ∈ arcs r (j :: tail) r ∧
      cutWeight (fun u v : I × Bool => moment {(u,v)})
        (CombGap.column i ∪ CombGap.column k) ≠ 2 := by
  by_contra hn
  push_neg at hn
  have hsigned := (signed_optimum (I := I) (d := 1) (by omega)).1
  have hcolumns : ∀ i,
      cutWeight (fun u v : I × Bool => moment {(u,v)})
        (CombGap.column i) = 2 := by
    intro i
    exact moment_column_cuts (d := 1) (by omega) i
  have hpairs : ∀ i k, (i,k) ∈ arcs r (j :: tail) r →
      cutWeight (fun u v : I × Bool => moment {(u,v)})
        (CombGap.column i ∪ CombGap.column k) = 2 := by
    intro i k hik
    exact hn i k hik
  have hdp := PairLifting.signed_one_cycle_bound hsigned (by omega)
    CombGap.cost CombGap.symm r j tail hcycle hcolumns hpairs
  let result := dpSolve CombGap.cost r (j :: tail)
  have htour : IsTour (result.anchor r) (result.tail r (j :: tail)) :=
    dpSolve_witness_isTour CombGap.cost r (j :: tail) hcycle.columnOrder
  have hcost : pathCost CombGap.cost (result.anchor r)
      (result.tail r (j :: tail)) (result.anchor r) =
        dpMinCost CombGap.cost r (j :: tail) :=
    dpSolve_witness_pathCost CombGap.cost r (j :: tail)
  have hlower := CombGap.tour_lower hodd htour
  rw [hcost] at hlower
  have hvalue := (signed_optimum (I := I) (d := 1) (by omega)).2
  linarith

private def relevant {W : Type*} [Fintype W] [DecidableEq W]
    (F : Finset (Finset W)) : Finset (Finset W) :=
  F.filter fun A => 2 ≤ A.card ∧ 2 ≤ Aᶜ.card

private theorem tight_iff_relevant {W : Type*} [Fintype W] [DecidableEq W]
    {x : W → W → ℝ} (hx : SubtourFeasible x) (F : Finset (Finset W)) :
    Tight F x ↔ Tight (relevant F) x := by
  constructor
  · intro h A hA hne hproper
    exact h A (mem_filter.mp hA).1 hne hproper
  · intro h A hA hne hproper
    by_cases hcard : 2 ≤ A.card
    · by_cases hcomp : 2 ≤ Aᶜ.card
      · exact h A (mem_filter.mpr ⟨hA,hcard,hcomp⟩) hne hproper
      · have hcpos : 0 < Aᶜ.card := card_pos.mpr (by
          rw [nonempty_iff_ne_empty]
          intro he
          apply hproper
          rw [← compl_compl A,he,compl_empty])
        have hcone : Aᶜ.card = 1 := by omega
        obtain ⟨v,hv⟩ := card_eq_one.mp hcone
        rw [← cutWeight_compl hx.symm A,hv]
        exact hx.degree_two v
    · have hacard : A.card = 1 := by
        have : 0 < A.card := card_pos.mpr hne
        omega
      obtain ⟨v,hv⟩ := card_eq_one.mp hacard
      rw [hv]
      exact hx.degree_two v

/-- A two-city part is a binary subtree. -/
def pairTree (i : Fin 3) : TreeBalance.BinTree (Fin 3 × Bool) :=
  .node (.leaf (i,false)) (.leaf (i,true))

/-- This tree has one trivalent internal junction after the root is removed. -/
def threePairTree : TreeBalance.BinTree (Fin 3 × Bool) :=
  .node (.node (pairTree 0) (pairTree 1)) (pairTree 2)

theorem threePairTree_disjoint : threePairTree.DisjointSubtrees := by
  simp [threePairTree,pairTree,TreeBalance.BinTree.DisjointSubtrees,
    TreeBalance.BinTree.leaves,Finset.disjoint_left]

theorem threePairTree_full : threePairTree.leaves = univ := by
  decide +kernel

private theorem threePairTree_relevant :
    relevant threePairTree.sides = PairFace.cuts 0 ([1,2] : List (Fin 3)) := by
  decide +kernel

private theorem three_cycle :
    IsSeparatedCycle (0 : Fin 3) ([1,2] : List (Fin 3)) := by
  refine ⟨?_,?_,?_⟩
  · refine ⟨by simp,by simp,?_⟩
    intro i
    fin_cases i <;> simp
  · intro i j hij
    simp [arcs] at hij
    rcases hij with h | h | h <;> simp [h]
  · intro i j k hij hjk
    simp [arcs] at hij hjk
    rcases hij with h | h | h <;> rcases hjk with h' | h' | h' <;>
      simp_all

private theorem three_projection_eq :
    BinaryFace.projection 1 threePairTree.sides =
      BinaryFace.projection 1 (PairFace.cuts 0 ([1,2] : List (Fin 3))) := by
  ext x
  constructor
  · rintro ⟨ht,m,hm,rfl⟩
    refine ⟨?_,m,hm,rfl⟩
    rw [← threePairTree_relevant]
    exact (tight_iff_relevant hm.projection threePairTree.sides).mp ht
  · rintro ⟨ht,m,hm,rfl⟩
    refine ⟨?_,m,hm,rfl⟩
    apply (tight_iff_relevant hm.projection threePairTree.sides).mpr
    rw [threePairTree_relevant]
    exact ht

private theorem three_face_eq (a : Fin 3 × Bool) :
    {x ∈ points a | Tight threePairTree.sides x} =
      {x ∈ points a | Tight (PairFace.cuts 0 ([1,2] : List (Fin 3))) x} := by
  ext x
  constructor
  · rintro ⟨hx,ht⟩
    refine ⟨hx,?_⟩
    rw [← threePairTree_relevant]
    exact (tight_iff_relevant hx.1 threePairTree.sides).mp ht
  · rintro ⟨hx,ht⟩
    refine ⟨hx,?_⟩
    apply (tight_iff_relevant hx.1 threePairTree.sides).mpr
    rw [threePairTree_relevant]
    exact ht

/-- Level one is exact at one trivalent junction with three two-city branches.
The subtour tests exclude the first local parity obstruction. -/
theorem three_pair_binary_exact (a : Fin 3 × Bool) :
    BinaryFace.projection 1 threePairTree.sides =
      convexHull ℝ {x ∈ points a | Tight threePairTree.sides x} := by
  rw [three_projection_eq,three_face_eq]
  exact PairFace.exact_projection (by norm_num) a 0 1 [2] three_cycle le_rfl

#print axioms moment_tight_columns
#print axioms no_anti_joint
#print axioms five_flat_strict
#print axioms cycle_pair_obstruction
#print axioms three_pair_binary_exact

end
end BinaryOne
