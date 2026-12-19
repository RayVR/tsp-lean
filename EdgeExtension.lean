import MatchingCoupling

/-!
# Edge extension of finite mixtures

This file extends a finite mixture on `I` with a fiber table on `U × W`.
The joint mixture keeps the marginal on `I` and each fiber weight on `U × W`.
-/

namespace RailBridge

open Finset

noncomputable section

/-- If a finite mixture on `I` and a table on `U × W` have equal fiber sums,
they have a joint extension on `I × W`. -/
theorem extend_by_edge {I U W : Type} [Fintype I] [Fintype U] [Fintype W] [DecidableEq U]
    (μ : I → ℝ) (R : I → U) (K : U → W → ℝ) (hp : ∀ i, 0 ≤ μ i) (hk : ∀ u w, 0 ≤ K u w)
    (hm : ∀ u, (∑ i, if R i = u then μ i else 0) = ∑ w, K u w) :
    ∃ z : I × W → ℝ, (∀ t, 0 ≤ z t) ∧ (∀ i, ∑ w, z (i, w) = μ i) ∧
      (∀ u w, (∑ i, if R i = u then z (i, w) else 0) = K u w) := by
  letI : DecidableEq I := Classical.decEq I
  letI : DecidableEq W := Classical.decEq W
  let q : W → ℝ := fun w => ∑ u, K u w
  have hq : ∀ w, 0 ≤ q w := fun w => sum_nonneg fun u _ => hk u w
  have hcol : ∀ w, ∑ u, K u w = ∑ w', if id w' = w then q w' else 0 := by
    intro w
    simp [q]
  obtain ⟨w, hw0, hwrow, _, hwblock⟩ :=
    OddMatching.coupling μ q R id K hp hq hk (fun u => (hm u).symm) hcol
  refine ⟨fun t => w t.1 t.2, fun t => hw0 t.1 t.2, hwrow, ?_⟩
  intro u w'
  rw [← hwblock u w']
  apply sum_congr rfl
  intro i _
  by_cases hi : R i = u
  · simp [hi]
  · simp [hi]

/-- The weighted cost of an edge extension is equal to the sum of the state cost and the table cost. -/
theorem extend_by_edge_cost {I U W : Type} [Fintype I] [Fintype U] [Fintype W] [DecidableEq U]
    (μ : I → ℝ) (R : I → U) (K : U → W → ℝ) (z : I × W → ℝ)
    (f : I → ℝ) (d : U → W → ℝ)
    (hμ : ∀ i, ∑ w, z (i, w) = μ i)
    (hK : ∀ u w, (∑ i, if R i = u then z (i, w) else 0) = K u w) :
    (∑ t, z t * (f t.1 + d (R t.1) t.2)) =
      (∑ i, μ i * f i) + ∑ u, ∑ w, K u w * d u w := by
  have hsplit :
      (∑ t : I × W, z t * (f t.1 + d (R t.1) t.2)) =
        (∑ t : I × W, z t * f t.1) + ∑ t : I × W, z t * d (R t.1) t.2 := by
    simp_rw [mul_add, sum_add_distrib]
  rw [hsplit]
  congr 1
  · rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    dsimp only
    rw [← sum_mul, hμ i]
  · rw [Fintype.sum_prod_type, sum_comm]
    dsimp only
    calc
      ∑ w, ∑ i, z (i, w) * d (R i) w =
          ∑ w, ∑ u, K u w * d u w := by
        apply sum_congr rfl
        intro w _
        rw [← sum_fiberwise (univ : Finset I) R (fun i => z (i, w) * d (R i) w)]
        apply sum_congr rfl
        intro u _
        calc
          ∑ i ∈ univ.filter (fun i => R i = u), z (i, w) * d (R i) w =
              ∑ i ∈ univ.filter (fun i => R i = u), z (i, w) * d u w := by
            apply sum_congr rfl
            intro i hi
            rw [(mem_filter.mp hi).2]
          _ = (∑ i ∈ univ.filter (fun i => R i = u), z (i, w)) * d u w := by
            rw [sum_mul]
          _ = K u w * d u w := by
            rw [sum_filter, hK u w]
      _ = ∑ u, ∑ w, K u w * d u w := sum_comm

#print axioms extend_by_edge
#print axioms extend_by_edge_cost

end

end RailBridge
