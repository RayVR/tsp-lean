import TripleParity
import TourCertificate

/-!
# A tour certificate for the parity tensor

Nineteen listed tours give the exact edge margins of the parity tensor.
-/

namespace TripleParity

open Finset Set FractionalCuts TourHull TourCertificate TSPRealTours

noncomputable section

abbrev TourIndex := Fin 19

def certificateWeight : TourIndex → ℕ :=
  ![11, 1, 18, 1, 21, 16, 25, 27, 33, 1, 12, 71, 20, 21, 13, 17, 13, 4, 11]

def certificateTour : TourIndex → List City := ![
  [1, 2, 3, 4, 5, 6, 7],
  [1, 3, 5, 7, 2, 4, 6],
  [2, 3, 4, 5, 6, 7, 1],
  [4, 5, 6, 7, 1, 2, 3],
  [4, 6, 1, 3, 5, 7, 2],
  [5, 6, 7, 1, 2, 3, 4],
  [5, 7, 2, 4, 6, 1, 3],
  [6, 7, 1, 2, 3, 4, 5],
  [6, 1, 3, 5, 7, 2, 4],
  [7, 1, 2, 3, 4, 5, 6],
  [7, 2, 4, 6, 1, 3, 5],
  [3, 6, 2, 5, 1, 4, 7],
  [4, 1, 3, 7, 2, 5, 6],
  [4, 6, 1, 7, 3, 2, 5],
  [1, 5, 4, 2, 6, 3, 7],
  [2, 4, 1, 7, 3, 5, 6],
  [1, 5, 4, 7, 3, 2, 6],
  [3, 2, 6, 4, 1, 5, 7],
  [3, 4, 2, 6, 7, 1, 5]]

theorem certificateTour_isTour (i : TourIndex) :
    IsTour (0 : City) (certificateTour i) := by
  fin_cases i <;>
    refine ⟨by decide, by decide, ?_⟩ <;>
    intro v <;> fin_cases v <;> simp [certificateTour]

theorem certificateWeight_sum : ∑ i, certificateWeight i = 336 := by
  decide

theorem certificate_edge_counts (u v : City) :
    28 * ∑ b, tensorN u v b =
      ∑ i, certificateWeight i *
        pathEdgeCount u v (0 : City) (certificateTour i) 0 := by
  fin_cases u <;> fin_cases v <;> decide

theorem certificate_edge_margins (u v : City) :
    (336 : ℝ) * used tensor u v =
      ∑ i, (certificateWeight i : ℝ) *
        tourEdge (0 : City) (certificateTour i) u v := by
  simp_rw [tourEdge_eq_count]
  change 336 * (∑ b, (tensorN u v b : ℝ) / 12) =
    ∑ i, (certificateWeight i : ℝ) *
      (pathEdgeCount u v (0 : City) (certificateTour i) 0 : ℝ)
  rw [← sum_div]
  norm_num [div_eq_mul_inv]
  ring_nf
  have h := congrArg (fun z : ℕ => (z : ℝ)) (certificate_edge_counts u v)
  norm_num only [Nat.cast_mul, Nat.cast_sum] at h
  simpa only [mul_comm] using h

/-- The used edge table of the parity tensor is an exact tour mixture. -/
theorem used_tensor_mem_tour_hull :
    used tensor ∈ convexHull ℝ (points (0 : City)) := by
  apply mem_convexHull_of_scaled_tours (I := TourIndex)
    (show 3 ≤ Fintype.card City by decide) (0 : City) 336 (by decide)
    certificateWeight certificateTour certificateTour_isTour certificateWeight_sum
  exact certificate_edge_margins

#print axioms certificateTour_isTour
#print axioms certificateWeight_sum
#print axioms certificate_edge_counts
#print axioms certificate_edge_margins
#print axioms used_tensor_mem_tour_hull

end
end TripleParity
