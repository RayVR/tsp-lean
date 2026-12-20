import CapMarked
import StarHalf

/-!
# Maximum edge weight in a 4-regular multigraph

The number of edges in a 4-regular multigraph is equal to `2 * Fintype.card V`.
Thus, one edge has a weight equal to or more than the mean weight of all edges.
-/

namespace RailBridge.TwoPort
open Finset
variable {V E : Type} [Fintype V] [Nonempty V] [Fintype E] {g : E → V × V}

omit [Nonempty V] in
private lemma card_edges (hr : ∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 4 * ∑ v, q v) :
    Fintype.card E = 2 * Fintype.card V := by
  have h := hr (fun _ => 1)
  simp only [sum_const, card_univ, smul_eq_mul, mul_one] at h
  omega

/-- One edge has a weight equal to or more than the mean weight of all edges. -/
theorem heavy_edge (hr : ∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 4 * ∑ v, q v)
    (w : E → ℝ) :
    ∃ e : E, (1 / 2 : ℝ) * (∑ i, w i) ≤ (Fintype.card V : ℝ) * w e := by
  have hcard : Fintype.card E = 2 * Fintype.card V := card_edges hr
  have hne : (univ : Finset E).Nonempty := by
    rw [← card_pos, card_univ, hcard]
    have hv : 0 < Fintype.card V := Fintype.card_pos
    omega
  obtain ⟨e, _, hmax⟩ := exists_max_image univ w hne
  refine ⟨e, ?_⟩
  have hsum : ∑ i : E, w i ≤ (Fintype.card E : ℝ) * w e := by
    calc
      ∑ i : E, w i ≤ ∑ _i : E, w e := sum_le_sum fun i _ => hmax i (mem_univ i)
      _ = (Fintype.card E : ℝ) * w e := by simp
  have hcardR : (Fintype.card E : ℝ) = 2 * (Fintype.card V : ℝ) := by exact_mod_cast hcard
  rw [hcardR] at hsum
  linarith

#print axioms heavy_edge

end RailBridge.TwoPort

/-!
# The half-integral bound from one inequality

Use an edge of maximum price at the first port.
A loopless quartic graph on `n` vertices has `2n` edges.
Thus one edge saves a fraction `1/(2n)` or more of the total repair allowance.
-/

namespace RailBridge.TwoPort
open Finset TSPRealTours FractionalCuts

variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]

/-- The bound uses only the three assignments with two ports of each color. -/
theorem triangle_tours (hb : TriangleRule (Fintype.card V)) {x : V → V → ℝ}
    (hx : SubtourFeasible x) (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = (m : ℝ)) (r : V) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List V),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤
        (4 / 3 - 1 / (6 * (Fintype.card V : ℝ))) * objective c x := by
  classical
  obtain ⟨E, _, g, hl, hr, hc, rfl⟩ := half_graph hx hh
  have hm := marked_price hb hl (single_boundary hl hr) hc
  obtain ⟨e, _⟩ := heavy_edge hr (fun _ => 0)
  have heq : 1 / (6 * (Fintype.card V : ℝ)) = (1 / 2) / (3 * (Fintype.card V : ℝ)) := by
    rw [div_div]
    ring
  rw [heq]
  apply star_tours (1/2) r (hm e).1
  intro w hw
  obtain ⟨j, hj⟩ := heavy_edge hr w
  obtain ⟨s, H, he, hred, hblue, hp⟩ := (hm j).2 w hw
  refine ⟨s, H, he, hred, hblue, ?_⟩
  have hn : 0 ≤ (Fintype.card V : ℝ) := by positivity
  linarith only [mul_le_mul_of_nonneg_left hp hn, hj]

#print axioms triangle_tours

end RailBridge.TwoPort
