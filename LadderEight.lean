import FactorOptimum
import OptimalFace
import TourCutParity

/-!
# The eight-city Möbius ladder

No mixture of tours gives each edge of the cubic ladder weight two thirds.
-/

namespace LadderEight

open Finset FractionalCuts TourHull TSPRealTours SelectedCutTours
open scoped BigOperators

noncomputable section

abbrev City := Fin 8

/-- The four opposite edges in the two orientations. -/
def oppositeEdge (i j : City) : Prop :=
  j.val = (i.val + 4) % 8

/-- The eight undirected rim edges. -/
def rimEdge (i j : City) : Prop :=
  j.val = (i.val + 1) % 8 ∨ i.val = (j.val + 1) % 8

/-- The support graph is the union of the rim and opposite matchings. -/
def ladderEdge (i j : City) : Prop := rimEdge i j ∨ oppositeEdge i j

instance oppositeEdgeDecidable (i j : City) : Decidable (oppositeEdge i j) := by
  unfold oppositeEdge
  infer_instance

instance rimEdgeDecidable (i j : City) : Decidable (rimEdge i j) := by
  unfold rimEdge
  infer_instance

instance ladderEdgeDecidable (i j : City) : Decidable (ladderEdge i j) := by
  unfold ladderEdge
  infer_instance

/-- Each ladder edge has weight two thirds. -/
def point (i j : City) : ℝ := if ladderEdge i j then 2 / 3 else 0

/-- Unit cost on opposite matching edges. -/
def oppositeCost (i j : City) : ℝ :=
  edgeInd 0 4 i j + edgeInd 1 5 i j + edgeInd 2 6 i j + edgeInd 3 7 i j

/-- Each edge that is not in the ladder has cost one. -/
def badCost (i j : City) : ℝ := if ladderEdge i j then 0 else 1

def parityShore : Finset City := {0, 2, 4, 6}

def shoreA : Finset City := {0, 1, 4, 5}

def shoreB : Finset City := {1, 2, 5, 6}

theorem oppositeEdge_symm (i j : City) : oppositeEdge i j ↔ oppositeEdge j i := by
  fin_cases i <;> fin_cases j <;> norm_num [oppositeEdge]

theorem ladderEdge_symm (i j : City) : ladderEdge i j ↔ ladderEdge j i := by
  fin_cases i <;> fin_cases j <;> norm_num [ladderEdge, rimEdge, oppositeEdge]

theorem point_symm (i j : City) : point i j = point j i := by
  unfold point
  rw [if_congr (ladderEdge_symm i j) rfl rfl]

theorem oppositeCost_symm (i j : City) : oppositeCost i j = oppositeCost j i := by
  unfold oppositeCost
  rw [edgeInd_symm 0 4 i j, edgeInd_symm 1 5 i j,
    edgeInd_symm 2 6 i j, edgeInd_symm 3 7 i j]

private theorem oppositeCost_eq_indicator (i j : City) :
    oppositeCost i j = if oppositeEdge i j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    unfold oppositeCost edgeInd oppositeEdge <;>
    repeat' first | rw [if_pos (by decide)] | rw [if_neg (by decide)] <;>
    norm_num
  all_goals decide

theorem point_bad_value : objective badCost point = 0 := by
  unfold objective
  have hterm (i j : City) : badCost i j * point i j = 0 := by
    by_cases h : ladderEdge i j <;> simp [badCost, point, h]
  simp_rw [hterm]
  simp

private theorem opposite_objective {z : City → City → ℝ}
    (hz : ∀ i j, z i j = z j i) :
    objective oppositeCost z = z 0 4 + z 1 5 + z 2 6 + z 3 7 := by
  unfold oppositeCost
  rw [CutObjectives.objective_add, CutObjectives.objective_add,
    CutObjectives.objective_add,
    CutObjectives.objective_edge_value hz, CutObjectives.objective_edge_value hz,
    CutObjectives.objective_edge_value hz, CutObjectives.objective_edge_value hz]

theorem point_opposite_value : objective oppositeCost point = 8 / 3 := by
  rw [opposite_objective point_symm]
  have h04 : ladderEdge 0 4 := by decide
  have h15 : ladderEdge 1 5 := by decide
  have h26 : ladderEdge 2 6 := by decide
  have h37 : ladderEdge 3 7 := by decide
  simp [point, h04, h15, h26, h37]
  norm_num

private theorem partition_edge {i j : City} (h : ladderEdge i j) :
    CutObjectives.delta parityShore i j + oppositeCost i j = 1 := by
  rw [oppositeCost_eq_indicator]
  fin_cases i <;> fin_cases j <;>
    unfold CutObjectives.delta parityShore oppositeEdge at * <;>
    repeat' first | rw [if_pos (by decide)] | rw [if_neg (by decide)] <;>
    norm_num [ladderEdge, rimEdge] at h ⊢
  all_goals unfold oppositeEdge at h; norm_num at h

private theorem supported_tour_opposite_le {r : City} {z : City → City → ℝ}
    (hz : z ∈ points r) (hbad : objective badCost z = 0) :
    objective oppositeCost z ≤ 2 := by
  have hzero (i j : City) (h : ¬ ladderEdge i j) : z i j = 0 := by
    have hterm (u v : City) : 0 ≤ badCost u v * z u v :=
      mul_nonneg (by by_cases huv : ladderEdge u v <;> simp [badCost, huv])
        (hz.1.nonneg u v)
    have hsum : ∑ u, ∑ v, badCost u v * z u v = 0 := by
      unfold objective at hbad
      linarith
    have hrow := (sum_eq_zero_iff_of_nonneg
      (fun u _ ↦ sum_nonneg fun v _ ↦ hterm u v)).mp hsum i (mem_univ i)
    have hedge := (sum_eq_zero_iff_of_nonneg
      (fun v _ ↦ hterm i v)).mp hrow j (mem_univ j)
    simpa [badCost, h] using hedge
  have hpart (i j : City) :
      (CutObjectives.delta parityShore i j + oppositeCost i j) * z i j = z i j := by
    by_cases h : ladderEdge i j
    · rw [partition_edge h, one_mul]
    · rw [hzero i j h, mul_zero]
  have hone : objective (fun _ _ : City ↦ (1 : ℝ)) z = 8 := by
    unfold objective
    simp_rw [one_mul, hz.1.row_sum]
    norm_num
  have hpartition :
      cutWeight z parityShore + objective oppositeCost z = 8 := by
    rw [← CutObjectives.objective_delta hz.1.symm]
    rw [← CutObjectives.objective_add]
    unfold objective
    simp only [Pi.add_apply]
    simp_rw [hpart]
    simpa [objective] using hone
  have hopp_le_four : objective oppositeCost z ≤ 4 := by
    rw [opposite_objective hz.1.symm]
    have hle (i j : City) : z i j ≤ 1 := by
      rcases hz.2.1 i j with h | h
      · rw [h]
        norm_num
      · rw [h]
    linarith [hle 0 4, hle 1 5, hle 2 6, hle 3 7]
  by_cases hle : objective oppositeCost z ≤ 2
  · exact hle
  exfalso
  have hopp_gt : 2 < objective oppositeCost z := lt_of_not_ge hle
  obtain ⟨l, hl, ho⟩ := hz.2.2
  let color : City → Bool := fun i ↦ decide (i ∈ parityShore)
  have hcut : cutWeight z parityShore = (crossing color r l r : ℝ) := by
    rw [← CutObjectives.objective_delta hz.1.symm, ho _ (CutObjectives.delta_symm parityShore)]
    exact (TourDecomposition.crossing_eq_pathCost color r r l).symm
  have hlowerR : (4 : ℝ) ≤ crossing color r l r := by
    rw [hcut] at hpartition
    linarith
  have hupperR : (crossing color r l r : ℝ) < 6 := by
    rw [hcut] at hpartition
    linarith
  have hlower : 4 ≤ crossing color r l r := by exact_mod_cast hlowerR
  have hupper : crossing color r l r < 6 := by exact_mod_cast hupperR
  have heven := closed_crossing color r l
  have hcross : crossing color r l r = 4 := by omega
  have hopp : objective oppositeCost z = 4 := by
    rw [hcut, hcross] at hpartition
    norm_num at hpartition
    linarith
  have hform := opposite_objective hz.1.symm
  rw [hopp] at hform
  have hle (i j : City) : z i j ≤ 1 := by
    rcases hz.2.1 i j with h | h
    · rw [h]
      norm_num
    · rw [h]
  have h04 : z 0 4 = 1 := by
    apply le_antisymm (hle 0 4)
    linarith [hle 1 5, hle 2 6, hle 3 7]
  have h15 : z 1 5 = 1 := by
    apply le_antisymm (hle 1 5)
    linarith [hle 0 4, hle 2 6, hle 3 7]
  have h26 : z 2 6 = 1 := by
    apply le_antisymm (hle 2 6)
    linarith [hle 0 4, hle 1 5, hle 3 7]
  have h37 : z 3 7 = 1 := by
    apply le_antisymm (hle 3 7)
    linarith [hle 0 4, hle 1 5, hle 2 6]
  have row0 : z 0 1 + z 0 7 = 1 := by
    have h := hz.1.row_sum 0
    rw [Fin.sum_univ_eight] at h
    rw [hz.1.diag_zero, hzero 0 2 (by decide), hzero 0 3 (by decide), h04,
      hzero 0 5 (by decide), hzero 0 6 (by decide)] at h
    linarith
  have row1 : z 0 1 + z 1 2 = 1 := by
    have h := hz.1.row_sum 1
    rw [Fin.sum_univ_eight] at h
    rw [hz.1.symm 1 0, hz.1.diag_zero, hzero 1 3 (by decide),
      hzero 1 4 (by decide), h15, hzero 1 6 (by decide), hzero 1 7 (by decide)] at h
    linarith
  have row2 : z 1 2 + z 2 3 = 1 := by
    have h := hz.1.row_sum 2
    rw [Fin.sum_univ_eight] at h
    rw [hzero 2 0 (by decide), hz.1.symm 2 1, hz.1.diag_zero,
      hzero 2 4 (by decide), hzero 2 5 (by decide), h26,
      hzero 2 7 (by decide)] at h
    linarith
  have row3 : z 2 3 + z 3 4 = 1 := by
    have h := hz.1.row_sum 3
    rw [Fin.sum_univ_eight] at h
    rw [hzero 3 0 (by decide), hzero 3 1 (by decide), hz.1.symm 3 2,
      hz.1.diag_zero, hzero 3 5 (by decide), hzero 3 6 (by decide), h37] at h
    linarith
  have row4 : z 3 4 + z 4 5 = 1 := by
    have h := hz.1.row_sum 4
    rw [Fin.sum_univ_eight] at h
    rw [hz.1.symm 4 0, h04, hzero 4 1 (by decide), hzero 4 2 (by decide),
      hz.1.symm 4 3, hz.1.diag_zero, hzero 4 6 (by decide),
      hzero 4 7 (by decide)] at h
    linarith
  have row5 : z 4 5 + z 5 6 = 1 := by
    have h := hz.1.row_sum 5
    rw [Fin.sum_univ_eight] at h
    rw [hzero 5 0 (by decide), hz.1.symm 5 1, h15, hzero 5 2 (by decide),
      hzero 5 3 (by decide), hz.1.symm 5 4, hz.1.diag_zero,
      hzero 5 7 (by decide)] at h
    linarith
  have row6 : z 5 6 + z 6 7 = 1 := by
    have h := hz.1.row_sum 6
    rw [Fin.sum_univ_eight] at h
    rw [hzero 6 0 (by decide), hzero 6 1 (by decide), hz.1.symm 6 2, h26,
      hzero 6 3 (by decide), hzero 6 4 (by decide), hz.1.symm 6 5,
      hz.1.diag_zero] at h
    linarith
  rcases hz.2.1 0 1 with h01 | h01
  · have h23 : z 2 3 = 0 := by linarith
    have h45 : z 4 5 = 0 := by linarith
    have h67 : z 6 7 = 0 := by linarith
    have h10 : z 1 0 = 0 := by rw [hz.1.symm]; exact h01
    have h32 : z 3 2 = 0 := by rw [hz.1.symm]; exact h23
    have h54 : z 5 4 = 0 := by rw [hz.1.symm]; exact h45
    have h76 : z 7 6 = 0 := by rw [hz.1.symm]; exact h67
    have hcrosszero (i : City) (hi : i ∈ shoreB) (j : City) (hj : j ∉ shoreB) :
        z i j = 0 := by
      fin_cases i <;> fin_cases j <;> simp [shoreB] at hi hj
      all_goals first
        | assumption
        | exact hzero _ _ (by decide)
    have hcutzero : cutWeight z shoreB = 0 := by
      unfold cutWeight crossWeight shoreB
      apply Finset.sum_eq_zero
      intro i hi
      apply Finset.sum_eq_zero
      intro j hj
      exact hcrosszero i hi j (by simpa [shoreB] using hj)
    have hcut := hz.1.subtour shoreB (by decide) (by decide)
    linarith
  · have h12 : z 1 2 = 0 := by linarith
    have h34 : z 3 4 = 0 := by linarith
    have h56 : z 5 6 = 0 := by linarith
    have h07 : z 0 7 = 0 := by linarith
    have h21 : z 2 1 = 0 := by rw [hz.1.symm]; exact h12
    have h43 : z 4 3 = 0 := by rw [hz.1.symm]; exact h34
    have h65 : z 6 5 = 0 := by rw [hz.1.symm]; exact h56
    have h70 : z 7 0 = 0 := by rw [hz.1.symm]; exact h07
    have hcrosszero (i : City) (hi : i ∈ shoreA) (j : City) (hj : j ∉ shoreA) :
        z i j = 0 := by
      fin_cases i <;> fin_cases j <;> simp [shoreA] at hi hj
      all_goals first
        | assumption
        | exact hzero _ _ (by decide)
    have hcutzero : cutWeight z shoreA = 0 := by
      unfold cutWeight crossWeight shoreA
      apply Finset.sum_eq_zero
      intro i hi
      apply Finset.sum_eq_zero
      intro j hj
      exact hcrosszero i hi j (by simpa [shoreA] using hj)
    have hcut := hz.1.subtour shoreA (by decide) (by decide)
    linarith

/-- No tour mixture gives the ladder point for a specified root. -/
theorem point_not_mem_tour_hull (r : City) : point ∉ convexHull ℝ (points r) := by
  intro hhull
  have hlower (z : City → City → ℝ) (hz : z ∈ points r) :
      0 ≤ objective badCost z := by
    apply objective_nonneg_of_entries hz.1
    intro i j
    by_cases hij : ladderEdge i j <;> simp [badCost, hij]
  obtain ⟨_, hface⟩ := mem_optimal_face hhull badCost 0 hlower
    (by rw [point_bad_value])
  obtain ⟨z, hz, hmin⟩ := minimum_of_mixture hface (fun i j ↦ -oppositeCost i j)
  have hneg (w : City → City → ℝ) :
      objective (fun i j ↦ -oppositeCost i j) w = -objective oppositeCost w := by
    unfold objective
    simp only [neg_mul, Finset.sum_neg_distrib]
    ring
  rw [hneg, hneg, point_opposite_value] at hmin
  have hupper := supported_tour_opposite_le hz.1 hz.2
  linarith

#print axioms point_not_mem_tour_hull

end

end LadderEight
