import FiveRails
import TourCertificate
import FactorOptimum

/-!
# An exact five-rail tour mixture

Twenty tours give the sharp factor of eleven tenths for the five-rail point.
-/

namespace FiveRailMix

open Finset FractionalCuts TSPRealTours TourHull TourCertificate

noncomputable section

abbrev City := FiveRails.City
abbrev Index := Fin 20

def railPairs : Finset (City × City) :=
  {(0,5), (1,6), (2,7), (3,8), (4,9)}

def capPairs : Finset (City × City) :=
  {(0,1), (1,2), (2,3), (3,4), (0,4),
   (5,7), (7,9), (6,9), (6,8), (5,8)}

def crossPairs : Finset (City × City) :=
  {(0,6), (0,7), (0,8), (0,9),
   (1,5), (1,7), (1,8), (1,9),
   (2,5), (2,6), (2,8), (2,9),
   (3,5), (3,6), (3,7), (3,9),
   (4,5), (4,6), (4,7), (4,8)}

def pairCount (P : Finset (City × City)) (u v : City) : ℕ :=
  ∑ e ∈ P, edgeUse e.1 e.2 u v

def pairTable (P : Finset (City × City)) (u v : City) : ℝ :=
  ∑ e ∈ P, edgeInd e.1 e.2 u v

def units (i j : City) : ℕ :=
  18 * pairCount railPairs i j + 9 * pairCount capPairs i j + pairCount crossPairs i j

def point (i j : City) : ℝ := units i j / 20

def tour : Index → List City := ![
  [1, 2, 7, 5, 8, 3, 6, 9, 4],
  [1, 6, 2, 7, 9, 4, 3, 8, 5],
  [1, 6, 4, 9, 7, 2, 3, 8, 5],
  [1, 6, 8, 3, 2, 7, 9, 4, 5],
  [1, 6, 8, 3, 4, 9, 7, 2, 5],
  [1, 6, 9, 2, 7, 5, 8, 3, 4],
  [1, 6, 9, 4, 7, 2, 3, 8, 5],
  [1, 6, 9, 4, 8, 3, 2, 7, 5],
  [1, 8, 6, 9, 4, 3, 2, 7, 5],
  [4, 3, 8, 2, 1, 6, 9, 7, 5],
  [4, 9, 1, 6, 8, 3, 2, 7, 5],
  [4, 9, 3, 8, 6, 1, 2, 7, 5],
  [4, 9, 6, 1, 2, 7, 3, 8, 5],
  [4, 9, 6, 1, 7, 2, 3, 8, 5],
  [4, 9, 7, 2, 1, 6, 8, 3, 5],
  [4, 9, 7, 2, 3, 8, 6, 1, 5],
  [5, 7, 2, 1, 6, 8, 3, 4, 9],
  [5, 7, 9, 4, 3, 2, 1, 6, 8],
  [5, 8, 3, 4, 9, 6, 1, 2, 7],
  [5, 8, 3, 4, 9, 7, 2, 1, 6]]

theorem tour_isTour (i : Index) : IsTour (0 : City) (tour i) := by
  fin_cases i <;>
    refine ⟨by decide, by decide, ?_⟩ <;>
    intro v <;> fin_cases v <;> simp [tour]

theorem edge_counts : ∀ u v : City,
    units u v = ∑ i, pathEdgeCount u v (0 : City) (tour i) 0 := by
  decide +kernel

theorem edge_margins (u v : City) :
    (20 : ℝ) * point u v = ∑ i, tourEdge (0 : City) (tour i) u v := by
  simp_rw [tourEdge_eq_count]
  unfold point
  norm_num [div_eq_mul_inv]
  ring_nf
  have h := congrArg (fun z : ℕ => (z : ℝ)) (edge_counts u v)
  norm_num only [Nat.cast_sum] at h
  exact h

theorem mem_tour_hull : point ∈ convexHull ℝ (points (0 : City)) := by
  apply mem_convexHull_of_scaled_tours (I := Index) (show 3 ≤ Fintype.card City by decide)
    (0 : City) 20 (by decide) (fun _ => 1) tour tour_isTour
  · simp
  · simpa using edge_margins

private theorem pairCount_cast (P : Finset (City × City)) (u v : City) :
    (pairCount P u v : ℝ) = pairTable P u v := by
  unfold pairCount pairTable
  push_cast
  apply sum_congr rfl
  intro e he
  by_cases h₁ : u = e.1 ∧ v = e.2 <;>
    by_cases h₂ : u = e.2 ∧ v = e.1 <;>
    simp [edgeUse, edgeInd, h₁, h₂]

private theorem point_decomposition :
    point = fun u v =>
      (9 / 10 : ℝ) * pairTable railPairs u v +
      (9 / 20 : ℝ) * pairTable capPairs u v +
      (1 / 20 : ℝ) * pairTable crossPairs u v := by
  funext u v
  unfold point units
  push_cast
  rw [pairCount_cast, pairCount_cast, pairCount_cast]
  ring

private theorem base_counts : ∀ u v : City,
    FiveRails.units u v = 2 * pairCount railPairs u v + pairCount capPairs u v := by
  decide +kernel

private theorem base_decomposition :
    FiveRails.point = fun u v =>
      pairTable railPairs u v + (1 / 2 : ℝ) * pairTable capPairs u v := by
  funext u v
  rw [FiveRails.point, base_counts]
  push_cast
  rw [pairCount_cast, pairCount_cast]
  ring

private theorem objective_pairTable {c : City → City → ℝ}
    (hc : ∀ u v, c u v = c v u) (P : Finset (City × City)) :
    objective (pairTable P) c = ∑ e ∈ P, c e.1 e.2 := by
  unfold pairTable
  rw [CutObjectives.objective_sum]
  exact sum_congr rfl fun e _ => CutObjectives.objective_edge_value hc e.1 e.2

set_option maxHeartbeats 10000000 in
private theorem cross_bound {c : City → City → ℝ}
    (hc : ∀ u v, c u v = c v u)
    (ht : ∀ u v w, c u w ≤ c u v + c v w) :
    (∑ e ∈ crossPairs, c e.1 e.2) ≤
      4 * (∑ e ∈ railPairs, c e.1 e.2) +
      2 * (∑ e ∈ capPairs, c e.1 e.2) := by
  have h06 := ht 0 1 6
  have h07 := ht 0 5 7
  have h08 := ht 0 5 8
  have h09 := ht 0 4 9
  have h15 := ht 1 0 5
  have h17 := ht 1 2 7
  have h18 := ht 1 6 8
  have h19 := ht 1 6 9
  have h25 := ht 2 7 5
  have h26 := ht 2 1 6
  have h28 := ht 2 3 8
  have h29 := ht 2 7 9
  have h35 := ht 3 8 5
  have h36 := ht 3 8 6
  have h37 := ht 3 2 7
  have h39 := ht 3 4 9
  have h45 := ht 4 0 5
  have h46 := ht 4 9 6
  have h47 := ht 4 9 7
  have h48 := ht 4 3 8
  simp [crossPairs, railPairs, capPairs]
  rw [hc 1 0] at h15
  rw [hc 7 5] at h25
  rw [hc 2 1] at h26
  rw [hc 8 5] at h35
  rw [hc 8 6] at h36
  rw [hc 3 2] at h37
  rw [hc 4 0] at h45
  rw [hc 9 6] at h46
  rw [hc 9 7] at h47
  rw [hc 4 3] at h48
  linarith

theorem metric_bound {c : City → City → ℝ}
    (hc : ∀ u v, c u v = c v u)
    (ht : ∀ u v w, c u w ≤ c u v + c v w) :
    objective c point ≤ (11 / 10 : ℝ) * objective c FiveRails.point := by
  rw [point_decomposition, base_decomposition]
  rw [CutObjectives.objective_comm c, CutObjectives.objective_comm c]
  simp only [CutObjectives.objective_add, CutObjectives.objective_mul, objective_pairTable hc]
  have h := cross_bound hc ht
  linarith

/-- Each symmetric metric has a tour at the sharp factor. -/
theorem tour_bound (c : City → City → ℝ)
    (hc : ∀ u v, c u v = c v u)
    (ht : ∀ u v w, c u w ≤ c u v + c v w) :
    ∃ l : List City, IsTour 0 l ∧
      pathCost c 0 l 0 ≤ (11 / 10 : ℝ) * objective c FiveRails.point := by
  obtain ⟨z, ⟨_, _, l, hl, hcost⟩, hle⟩ := minimum_of_mixture mem_tour_hull c
  exact ⟨l, hl, (hcost c hc).symm.trans_le (hle.trans (metric_bound hc ht))⟩

#print axioms tour_bound
#print axioms mem_tour_hull
#print axioms metric_bound

end
end FiveRailMix
