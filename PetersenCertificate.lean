import Petersen
import TourCertificate

/-!
# A tour certificate for one Petersen shortcut point

Thirty-six listed tours give the exact edge margins of the shortcut point.
-/

namespace Petersen

open Finset FractionalCuts TourHull TourCertificate TSPRealTours

noncomputable section

abbrev CertificateIndex := Fin 36

def certificateWeight : CertificateIndex → ℕ := ![
  137775, 18968, 30010, 19678, 433577, 2431041, 187637, 1128810, 2021936,
  1375787, 1085264, 2232982, 227136, 818395, 2214947, 1428358, 856409,
  875240, 1190547, 156044, 323162, 180385, 508627, 174489, 242420, 406705,
  9023, 397244, 209101, 325244, 85880, 226458, 75348, 58641, 40606, 15585]

def certificateTour : CertificateIndex → List City := ![
  [1, 3, 5, 7, 9, 2, 4, 6, 8],
  [2, 3, 4, 5, 6, 7, 8, 9, 1],
  [2, 4, 6, 8, 1, 3, 5, 7, 9],
  [4, 6, 8, 1, 3, 5, 7, 9, 2],
  [1, 4, 7, 2, 8, 3, 6, 9, 5],
  [4, 3, 2, 1, 6, 8, 5, 7, 9],
  [4, 9, 3, 7, 1, 6, 2, 5, 8],
  [1, 2, 3, 5, 8, 4, 9, 6, 7],
  [2, 7, 8, 3, 4, 9, 6, 1, 5],
  [1, 9, 4, 5, 7, 2, 3, 8, 6],
  [1, 2, 3, 4, 8, 5, 7, 9, 6],
  [4, 9, 7, 2, 1, 3, 8, 6, 5],
  [1, 6, 7, 9, 8, 3, 2, 4, 5],
  [3, 4, 9, 6, 7, 2, 1, 8, 5],
  [1, 6, 4, 3, 2, 7, 9, 8, 5],
  [1, 4, 9, 2, 6, 8, 3, 7, 5],
  [1, 7, 5, 2, 8, 6, 9, 3, 4],
  [3, 8, 1, 6, 9, 2, 5, 7, 4],
  [4, 2, 1, 7, 5, 9, 6, 3, 8],
  [1, 9, 3, 7, 2, 6, 8, 4, 5],
  [3, 2, 6, 9, 1, 4, 7, 5, 8],
  [2, 8, 5, 1, 9, 6, 3, 7, 4],
  [4, 5, 9, 6, 1, 8, 2, 3, 7],
  [2, 1, 4, 5, 8, 6, 3, 9, 7],
  [3, 9, 5, 8, 6, 1, 2, 4, 7],
  [4, 2, 8, 5, 3, 6, 1, 9, 7],
  [4, 7, 8, 6, 9, 3, 2, 1, 5],
  [1, 2, 5, 3, 4, 7, 9, 6, 8],
  [4, 9, 3, 2, 7, 6, 5, 1, 8],
  [1, 6, 2, 7, 8, 5, 3, 9, 4],
  [3, 2, 5, 9, 7, 8, 6, 1, 4],
  [4, 2, 3, 9, 7, 1, 6, 8, 5],
  [3, 6, 1, 2, 8, 4, 9, 7, 5],
  [1, 2, 5, 8, 3, 9, 7, 6, 4],
  [3, 1, 5, 8, 6, 2, 7, 9, 4],
  [2, 7, 5, 3, 9, 6, 1, 4, 8]]

/-- The projected edge table has value `4/9` on Petersen edges and `1/9` elsewhere. -/
def projectedUnits (u v : City) : ℕ :=
  if u = v then 0 else if adj u v then 4 else 1

def projectedPoint (u v : City) : ℝ := projectedUnits u v / 9

set_option maxHeartbeats 1000000 in
theorem certificateTour_isTour (i : CertificateIndex) :
    IsTour (0 : City) (certificateTour i) := by
  fin_cases i <;>
    refine ⟨by decide, by decide, ?_⟩ <;>
    intro v <;> fin_cases v <;> simp [certificateTour]

theorem certificateWeight_sum : ∑ i, certificateWeight i = 22149459 := by
  decide

theorem certificate_edge_counts (u v : City) :
    2461051 * projectedUnits u v =
      ∑ i, certificateWeight i *
        pathEdgeCount u v (0 : City) (certificateTour i) 0 := by
  fin_cases u <;> fin_cases v <;> decide

theorem certificate_edge_margins (u v : City) :
    (22149459 : ℝ) * projectedPoint u v =
      ∑ i, (certificateWeight i : ℝ) *
        tourEdge (0 : City) (certificateTour i) u v := by
  simp_rw [tourEdge_eq_count]
  unfold projectedPoint
  norm_num [div_eq_mul_inv]
  ring_nf
  have h := congrArg (fun z : ℕ => (z : ℝ)) (certificate_edge_counts u v)
  norm_num only [Nat.cast_mul, Nat.cast_sum] at h
  simpa only [mul_comm] using h

/-- One Petersen shortcut point is an exact mixture of Hamiltonian tours. -/
theorem projectedPoint_mem_tour_hull :
    projectedPoint ∈ convexHull ℝ (points (0 : City)) := by
  apply mem_convexHull_of_scaled_tours (I := CertificateIndex)
    (show 3 ≤ Fintype.card City by decide) (0 : City) 22149459 (by decide)
    certificateWeight certificateTour certificateTour_isTour certificateWeight_sum
  exact certificate_edge_margins

#print axioms certificateTour_isTour
#print axioms certificateWeight_sum
#print axioms certificate_edge_counts
#print axioms certificate_edge_margins
#print axioms projectedPoint_mem_tour_hull

end
end Petersen
