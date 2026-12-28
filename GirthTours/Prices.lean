import FixedLift.Exact
import FixedLift.Optimal
import DirectedExpansion
import SymmetricLimits

/-!
# A specified ratio on the lifted support

A constant charge per city makes the metric strict. Its size
relative to the base cost determines the exact ratio. It preserves
the set of optimal solutions of the lifted subtour problem.
-/

namespace RailBridge.GirthTours
open TSPRealTours FractionalCuts FundamentalMatch PairMeanCost DirectedExpansion
noncomputable section

variable {V U : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    [Fintype U] [DecidableEq U] [Nontrivial U]

theorem positive_lift {d : ℕ} {ρ σ : ℝ} (hρ : 1 < ρ) (hσ : ρ < σ)
    {c x : V → V → ℝ} {y : U → U → ℝ} {p : U → V} (hp : Function.Surjective p)
    (ho : StrictOptimum c x) (hx : 0 < objective c x) (hy : SubtourFeasible y)
    (hc : objective (fun i j => c (p i) (p j)) y = objective c x)
    {R : V} (hl : ∀ l, IsTour R l → σ * objective c x ≤ pathCost c R l R)
    (he : ∃ l, IsTour R l ∧ σ * objective c x = pathCost c R l R)
    (hd : ∀ k : ℕ, 0 < k →
      ((∃ z, IsLPOptimum (fun i j => c (p i) (p j)) z ∧ NatScaled k z) ↔ d ∣ k)) :
    ∃ (w : U → U → ℝ) (r : U),
      (∀ i, w i i = 0) ∧ (∀ i j, w i j = w j i) ∧
      (∀ i j, i ≠ j → 1 ≤ w i j) ∧
      (∀ i j k, i ≠ j → j ≠ k → w i k < w i j + w j k) ∧
      IsLPOptimum w y ∧ 0 < objective w y ∧
      (∀ l, IsTour r l → ρ * objective w y ≤ pathCost w r l r) ∧
      (∃ l, IsTour r l ∧ ρ * objective w y = pathCost w r l r) ∧
      ∀ k : ℕ, 0 < k → ((∃ z, IsLPOptimum w z ∧ NatScaled k z) ↔ d ∣ k) := by
  let B : ℝ := ((ρ-1) * Fintype.card U) / ((σ-ρ) * objective c x)
  have hs := mul_pos (sub_pos.mpr hσ) hx
  have hB : 0 < B := div_pos (mul_pos (sub_pos.mpr hρ) (by positivity)) hs
  let w := DirectedProjection.cost p c B
  let q := fun i j => c (p i) (p j)
  let r := cloneRoot p hp R
  have hr : p r = R := fiberRep_spec p hp R
  have hf (z : U → U → ℝ) (hz : SubtourFeasible z) :
      objective w z = B * objective q z + Fintype.card U :=
    SymmetricLimits.objective_cost_id q z B hz
  have hm (z : U → U → ℝ) : IsLPOptimum w z ↔ IsLPOptimum q z := by
    constructor
    · intro h
      refine ⟨h.1,fun t ht => ?_⟩
      have hl' := h.2 t ht
      rw [hf z h.1,hf t ht,add_le_add_iff_right] at hl'
      exact le_of_mul_le_mul_left hl' hB
    · intro h
      refine ⟨h.1,fun t ht => ?_⟩
      rw [hf z h.1,hf t ht]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (h.2 t ht) hB.le) _
  have htie : ρ * objective w y = B * (σ * objective c x) + Fintype.card U := by
    rw [hf y hy,show objective q y = objective c x from hc]
    have ht : B * ((σ-ρ)*objective c x) = (ρ-1) * Fintype.card U :=
      div_mul_cancel₀ _ hs.ne'
    linarith
  have hw := (hm y).mpr (lp_optimum_of_surjective_lift hp ho.symm ho.diag ho.triangle
    ho.optimum hy hc)
  refine ⟨w,r,DirectedProjection.cost_self p c B ho.diag,?_,?_,?_,hw,?_,?_,?_,?_⟩
  · intro i j
    simp only [w,DirectedProjection.cost,ho.symm (p i) (p j),eq_comm (a := i)]
  · intro i j hij
    have ht : 0 ≤ c (p i) (p j) := by
      by_cases he' : p i = p j
      · simp [he',ho.diag]
      · exact (ho.pos _ _ he').le
    simpa only [w,DirectedProjection.cost,if_neg hij] using
      le_add_of_nonneg_left (mul_nonneg hB.le ht) (a := (1:ℝ))
  · intro i j k hij hjk
    simp only [w,DirectedProjection.cost,if_neg hij,if_neg hjk]
    split <;> linarith [mul_le_mul_of_nonneg_left (ho.triangle (p i) (p j) (p k)) hB.le]
  · rw [hf y hy,show objective q y = objective c x from hc]
    positivity
  · intro l ht
    obtain ⟨l',ht',hc'⟩ := DirectedProjection.exists_shortcut_tour p hp c ho.triangle ht
    rw [hr] at ht' hc'
    rw [htie,DirectedProjection.cost_formula p c B ht]
    exact add_le_add_right (mul_le_mul_of_nonneg_left ((hl l' ht').trans hc') hB.le) _
  · obtain ⟨l,ht,h⟩ := he
    refine ⟨_,cloneTour_isTour p hp ht,?_⟩
    rw [htie,h,cloneTour_cost p hp c ho.diag B ht]
  · intro k hk
    simp only [hm]
    exact hd k hk

#print axioms positive_lift

end
end RailBridge.GirthTours
