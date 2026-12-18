import TightTurns
import TightNeighbor
import OuterTightEdge
import PositiveObstruction

/-!
# Geodesics through the support of a subtour point

In a smallest violation, each city lies on a shortest path for one edge of a
minimum tour. The two edges adjacent to the city have positive subtour weight.
The metric is the same at each city. The tour can change with the city.
-/

namespace FractionalCuts
open Finset TourHull TSPRealTours
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem positive_coordinate {S : Set (V → V → ℝ)} {y : V → V → ℝ}
    (hy : y ∈ convexHull ℝ S) {i j : V} (h : 0 < y i j) :
    ∃ z ∈ S, 0 < z i j := by
  by_contra! hle
  suffices y i j ≤ 0 from not_lt_of_ge this h
  have hsub : S ⊆ {z | z i j ≤ (0 : ℝ)} := fun z hz => hle z hz
  refine convexHull_min hsub ?_ hy
  intro a ha b hb s t hs ht _
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hs ha)
    (mul_nonpos_of_nonneg_of_nonpos ht hb)

/-- Each positive turn links two support edges to one edge in the mixture.
The two support edges are consecutive on a shortest path. -/
theorem turn_geodesic {x c : V → V → ℝ} {t : ℝ} {T : V → V → V → ℝ}
    (hx : SubtourFeasible x) (ht : 0 ≤ t)
    (h0 : ∀ i, c i i = 0) (hs : ∀ i j, c i j = c j i)
    (hp : ∀ i j, i ≠ j → 0 < c i j)
    (htri : ∀ i j k, c i k ≤ c i j + c j k)
    (hn : ∀ v a b, 0 ≤ T v a b) (he : ∀ v a b, T v a b = T v b a)
    (hz : ∀ v a b, v = a ∨ v = b ∨ a = b → T v a b = 0)
    (hT : ∀ v a b, 0 < T v a b → c v a + c v b = c a b)
    (hr : ∀ i j, 0 ≤ residual (fun a b => t * x a b) T i j)
    {v a b : V} (h : 0 < T v a b) :
    ∃ i j u w, 0 < x v i ∧ 0 < x v j ∧
      0 < residual (fun a b => t * x a b) T u w ∧
      c u i + c i v + c v j + c j w = c u w := by
  have hua : 0 < used T v a := h.trans_le
    (single_le_sum (fun k _ => hn v a k) (mem_univ b))
  have hub : 0 < used T v b := (h.trans_eq (he v a b)).trans_le
    (single_le_sum (fun k _ => hn v b k) (mem_univ a))
  obtain ⟨i, _, hi, hia⟩ := tight_neighbor_of_used hx.nonneg h0 hs hp htri hn hz hT hr hua
  obtain ⟨j, _, hj, hjb⟩ := tight_neighbor_of_used hx.nonneg h0 hs hp htri hn hz hT hr hub
  obtain ⟨u, w, huw, hpath⟩ := outer_tight_edge hx.nonneg ht hs h0 htri hp hn he hz hT h
  refine ⟨i, j, u, w, hi, hj, huw, ?_⟩
  have hui := htri u a i
  rw [hs a i] at hui
  rw [hs i v]
  linarith only [hia, hjb, hpath, hT v a b h, hui, htri j b w,
    htri u i w, htri i v w, htri v j w, hs i v]

/-- In a smallest violation, the same subtour point admits a positive extremal
metric with a support geodesic at each city. -/
theorem support_geodesics_of_gap
    (hn : 3 ≤ Fintype.card V) (r : V) {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hsmall : ∀ (W : Type) [Fintype W] [DecidableEq W],
      2 ≤ Fintype.card W → Fintype.card W < Fintype.card V →
      ∀ (s : W) (z : W → W → ℝ), SubtourFeasible z →
      ∀ d : W → W → ℝ, (∀ i j, d i j = d j i) → (∀ i, d i i = 0) →
      (∀ i j k, d i k ≤ d i j + d j k) →
      ∃ l, IsTour s l ∧ pathCost d s l s ≤ (4 / 3 : ℝ) * objective d z)
    (d : V → V → ℝ) (hd0 : ∀ a, d a a = 0) (hds : ∀ a b, d a b = d b a)
    (hdt : ∀ a b e, d a e ≤ d a b + d b e)
    (hgap : ∀ l, IsTour r l → (4 / 3 : ℝ) * objective d x < pathCost d r l r) :
    ∃ (c : V → V → ℝ) (t : ℝ),
      (∀ a, c a a = 0) ∧ (∀ a b, c a b = c b a) ∧
      (∀ a b e, c a e ≤ c a b + c b e) ∧ (∀ a b, a ≠ b → 0 < c a b) ∧
      objective c x = 1 ∧ 4 / 3 < t ∧
      (∀ z ∈ points r, t ≤ objective c z) ∧
      ∀ v, ∃ z ∈ points r, objective c z = t ∧
        ∃ i j u w, 0 < x v i ∧ 0 < x v j ∧ z u w = 1 ∧
          c u i + c i v + c v j + c j w = c u w := by
  obtain ⟨c, t, T, h0, hs, htri, hcx, ht, hlow, hTn, hTs, hTd, hT0, hm, hT, hy⟩ :=
    tight_turns_of_gap hn r hx d hd0 hds hdt (4/3) hgap
  have hp := positive_of_smaller_four_thirds hn r hx hsmall c hs h0 htri (by
    intro l hl
    obtain ⟨z, hz, hval⟩ := mem_of_tour hn hl
    rw [← hval c hs, hcx, mul_one]
    exact ht.trans_le (hlow z hz))
  have hz (v a b : V) (h : v = a ∨ v = b ∨ a = b) : T v a b = 0 := by
    rcases h with h | h | h
    · rw [← h, hT0]
    · rw [← h, hTs, hT0]
    rw [h, hTd]
  have hf := hull_feasible (r := r) (convexHull_mono (fun _ h => h.1) hy)
  refine ⟨c, t, h0, hs, htri, hp, hcx, ht, hlow, fun v => ?_⟩
  have hmass : 0 < ∑ a, used T v a := by rw [hm]; linarith
  obtain ⟨a, _, ha⟩ := exists_ne_zero_of_sum_ne_zero hmass.ne'
  obtain ⟨b, _, hb⟩ := exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨i, j, u, w, hi, hj, hpos, heq⟩ :=
    turn_geodesic hx (by linarith : 0 ≤ t) h0 hs hp htri hTn hTs hz hT hf.nonneg
      ((hTn v a b).lt_of_ne hb.symm)
  obtain ⟨z, ⟨hz, hcost⟩, hzw⟩ := positive_coordinate hy hpos
  exact ⟨z, hz, hcost, i, j, u, w, hi, hj, (hz.2.1 u w).resolve_left hzw.ne', heq⟩

#print axioms turn_geodesic
#print axioms support_geodesics_of_gap

end
end FractionalCuts
