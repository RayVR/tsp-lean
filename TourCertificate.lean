import TourHull

/-!
# Exact tour hull certificates

Integer weights on listed Hamiltonian tours certify tour-polytope membership.
-/

namespace TourCertificate

open Finset FractionalCuts TSPRealTours TourHull

noncomputable section

variable {V : Type*} {I : Type} [Fintype V] [DecidableEq V]

/-- The number of orientations of one edge that match two endpoints. -/
def edgeUse (p q u v : V) : ℕ :=
  (if u = p ∧ v = q then 1 else 0) + (if u = q ∧ v = p then 1 else 0)

/-- Count the uses of one undirected edge on a closed path. -/
def pathEdgeCount (p q : V) (r : V) : List V → V → ℕ
  | [], z => edgeUse p q r z
  | a :: l, z => edgeUse p q r a + pathEdgeCount p q a l z

/-- The symmetric edge value of a listed tour. -/
def tourEdge (r : V) (l : List V) (u v : V) : ℝ :=
  pathCost (edgeInd u v) r l r

omit [Fintype V] in theorem pathEdgeCount_cast (p q r z : V) (l : List V) :
    (pathEdgeCount p q r l z : ℝ) = pathCost (edgeInd p q) r l z := by
  induction l generalizing r with
  | nil => simp [pathEdgeCount, pathCost, edgeUse, edgeInd]
  | cons a l ih => simp [pathEdgeCount, pathCost, edgeUse, edgeInd, ih]

omit [Fintype V] in theorem tourEdge_eq_count (r : V) (l : List V) (u v : V) :
    tourEdge r l u v = pathEdgeCount u v r l r := by
  exact (pathEdgeCount_cast u v r r l).symm

theorem tourEdge_mem_points (hn : 3 ≤ Fintype.card V) {r : V} {l : List V}
    (ht : IsTour r l) : tourEdge r l ∈ points r := by
  obtain ⟨x, hx, hcost⟩ := TourHull.mem_of_tour hn ht
  have heq : x = tourEdge r l := by
    funext u v
    rw [← CutObjectives.objective_edge_value hx.1.symm]
    exact hcost (edgeInd u v) (edgeInd_symm u v)
  rwa [← heq]

/-- The edge margins agree with the nonnegative integer tour weights. -/
theorem mem_convexHull_of_scaled_tours [Fintype I]
    (hn : 3 ≤ Fintype.card V) (r : V) (scale : ℕ) (hscale : 0 < scale)
    (weight : I → ℕ) (tour : I → List V)
    (htour : ∀ i, IsTour r (tour i))
    (hsum : ∑ i, weight i = scale)
    {x : V → V → ℝ}
    (hmargin : ∀ u v, (scale : ℝ) * x u v =
      ∑ i, (weight i : ℝ) * tourEdge r (tour i) u v) :
    x ∈ convexHull ℝ (points r) := by
  rw [mem_convexHull_iff_exists_fintype]
  refine ⟨I, inferInstance, (fun i => (weight i : ℝ) / scale),
    (fun i => tourEdge r (tour i)), ?_, ?_, ?_, ?_⟩
  · intro i
    positivity
  · rw [← sum_div, ← Nat.cast_sum, hsum]
    exact div_self (by positivity)
  · exact fun i => tourEdge_mem_points hn (htour i)
  · funext u v
    simp only [sum_apply, Pi.smul_apply, smul_eq_mul]
    calc
      (∑ i, (weight i : ℝ) / scale * tourEdge r (tour i) u v) =
          (∑ i, (weight i : ℝ) * tourEdge r (tour i) u v) / scale := by
            rw [sum_div]
            apply sum_congr rfl
            intro i _
            ring
      _ = x u v := by
        rw [← hmargin u v]
        field_simp

#print axioms tourEdge_mem_points
#print axioms mem_convexHull_of_scaled_tours

end
end TourCertificate
