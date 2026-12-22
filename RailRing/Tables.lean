import RailRing.Rails
import TourHull

/-!
# The edge table of a ring of paths

The rail steps have weight one. Each flow entry gives the weight of an edge between two ends.
A complete packing gives a mixture of Hamiltonian tours for all symmetric costs.
-/

namespace RailRing
open Finset FractionalCuts CutObjectives RailBridge RailMixture TSPRealTours TourHull
noncomputable section

variable {V : Type} {n : ℕ} [NeZero n] {w : Flow n} {p : Weights n}
    {L : Fin n → List V}

theorem value_sum (r : V) (L : Fin n → List V) (p : Weights n) (c : V → V → ℝ) :
    (∑ u, p u * value r L (lap u) c) =
      (∑ u, p u) * (∑ i, line c (L i)) +
      ∑ i, ∑ a, ∑ b, load p i a b * arcCost r L c i a b := by
  simp only [value, mul_add, sum_add_distrib]
  rw [← sum_mul]
  congr 1
  simp only [load, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]

theorem value_load (r : V) (L : Fin n → List V) (p : Weights n) (hs : ∑ u, p u = 1)
    (c : V → V → ℝ) :
    value r L (load p) c = ∑ u, p u * value r L (lap u) c := by
  rw [value_sum, hs, one_mul]
  rfl

variable [DecidableEq V]

def table (r : V) (L : Fin n → List V) (w : Flow n) (s t : V) : ℝ :=
  (∑ e : RailEdge L, edgeInd (railEnds L e).1 (railEnds L e).2 s t) +
  ∑ i, ∑ a, ∑ b, w i a b * edgeInd (port r L i a) (port r L (i+1) (!b)) s t

theorem table_symm (r : V) (L : Fin n → List V) (w : Flow n) (s t : V) :
    table r L w s t = table r L w t s := by
  simp only [table, edgeInd_symm _ _ s t]

variable [Fintype V]

theorem table_objective (r : V) (L : Fin n → List V) (w : Flow n)
    {c : V → V → ℝ} (hc : ∀ a b, c a b = c b a) :
    objective c (table r L w) = value r L w c := by
  have h := sum_railEdges L c univ
  simp only [mem_univ, if_true] at h
  rw [objective_comm]
  unfold table value
  simp only [objective_add, objective_sum, objective_mul, objective_edge_value hc, h, arcCost]

theorem Rails.point (h : Rails L) (r : V) (u : Word n) :
    table r L (lap u) ∈ points r := by
  obtain ⟨l,hl,he⟩ := h.tour r u
  obtain ⟨x,hx,hc⟩ := mem_of_tour h.size_le hl
  have heq : table r L (lap u) = x := by
    funext a b
    have hs := edgeInd_symm a b
    rw [← objective_edge_value (table_symm r L (lap u)) a b,
      ← objective_edge_value hx.1.symm a b, hc _ hs, he _ hs, table_objective _ _ _ hs]
  rwa [heq]

theorem Rails.hull_of_load (h : Rails L) (r : V) (hp : ∀ u, 0 ≤ p u)
    (hs : ∑ u, p u = 1) : table r L (load p) ∈ convexHull ℝ (points r) := by
  apply TourHull.mem_convexHull h.size_le r (table_symm r L _)
  intro c hc
  obtain ⟨u,_,hu⟩ := exists_min_image (univ : Finset (Word n))
    (fun v => value r L (lap v) c) univ_nonempty
  obtain ⟨l,hl,he⟩ := h.tour r u
  refine ⟨l,hl,?_⟩
  rw [he c hc, table_objective _ _ _ hc, value_load r L p hs]
  calc
    _ = ∑ v, p v * value r L (lap u) c := by rw [← sum_mul, hs, one_mul]
    _ ≤ _ := sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hu v hv) (hp v)

#print axioms Rails.point
#print axioms Rails.hull_of_load

end
end RailRing
