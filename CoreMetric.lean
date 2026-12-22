import BlockRatio
import PricedWalkMetric
import QuarticWalkCost

/-!
# A metric that charges the core connections

A support edge costs the sum of its vertex prices.
Each connected even walk pays the price of two incidences at each vertex.
A core connector needs two more incidences at the shared vertex.
-/

namespace Petersen.Blocks
open Finset RailBridge RailBridge.Paired RailBridge.Branch FractionalCuts TSPRealTours
noncomputable section

variable {B E : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    [Fintype E] [DecidableEq E] {d : B × Fin 3 ≃ E × Bool}

private theorem incidence_floor {V D : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    [Fintype D] [DecidableEq D] {g : D → V × V} {x : D → ℕ}
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hc : Connected g (univ.filter fun e => 0 < x e))
    (he : ∀ v, Even (∑ e ∈ star g v, x e))
    (p : V → ℝ) (hp : ∀ v, 0 ≤ p v) (S : Finset V)
    (hs : ∀ v ∈ S, 4 ≤ ∑ e ∈ star g v, x e) :
    2 * (∑ v, p v) + 2 * (∑ v ∈ S, p v) ≤
      ∑ e, (x e : ℝ) * (p (g e).1 + p (g e).2) := by
  rw [price_visits hl,← univ_inter S,← filter_mem_eq_inter,sum_filter,mul_sum,mul_sum,
    ← sum_add_distrib]
  apply sum_le_sum
  intro v _
  by_cases hv : v ∈ S
  · have hh : (4 : ℝ) ≤ (↑(∑ e ∈ star g v, x e) : ℝ) := by exact_mod_cast hs v hv
    rw [if_pos hv]
    linarith [mul_le_mul_of_nonneg_right hh (hp v)]
  have hh : (2 : ℝ) ≤ (↑(∑ e ∈ star g v, x e) : ℝ) := by
    exact_mod_cast visit_lower hc he v
  rw [if_neg hv,mul_zero,add_zero]
  exact mul_le_mul_of_nonneg_right hh (hp v)

/-- For each price vector, one metric makes the half-edge point optimal and charges
each tour for a set of core connections. -/
theorem core_metric (hd : Distinct d) (hc : ThreeCuts d) (r : E ⊕ (B × Fin 8))
    (p : E ⊕ (B × Fin 8) → ℝ) (hp : ∀ v, 0 ≤ p v) :
    ∃ c : (E ⊕ (B × Fin 8)) → (E ⊕ (B × Fin 8)) → ℝ,
      (∀ u v, c u v = c v u) ∧ (∀ u, c u u = 0) ∧
      (∀ u v, 0 ≤ c u v) ∧ (∀ u v z, c u z ≤ c u v + c v z) ∧
      (∀ u v, u ≠ v → p u + p v ≤ c u v) ∧
      objective c (graphPoint 4 (network d piece)) = 2 * ∑ v, p v ∧
      (∀ z, SubtourFeasible z → objective c (graphPoint 4 (network d piece)) ≤ objective c z) ∧
      ∀ l, IsTour r l → ∃ A R : Finset E, (∀ b, Even (A ∩ star (cable d) b).card) ∧
        Connected (cable d) (A ∪ R) ∧
        2 * (∑ v, p v) + 2 * (∑ e ∈ R, p (.inl e)) ≤ pathCost c r l r := by
  let b := Classical.choice (inferInstance : Nonempty B)
  letI : Nontrivial (E ⊕ (B × Fin 8)) := ⟨.inr (b,0),.inr (b,1),by simp⟩
  obtain ⟨hg,hl,_⟩ := network_atom hd hc
  obtain ⟨c,cs,cz,cn,ct,cp,_,ho,hm,hwalk⟩ :=
    priced_walk_metric _ hl (network_connected hd hc) (hg.feasible hl) r p hp
  refine ⟨c,cs,cz,cn,ct,cp,ho,hm,?_⟩
  intro l h
  obtain ⟨x,hx,he,hw⟩ := hwalk l h
  obtain ⟨A,R,ha,hc',hr⟩ := project_visits hd hx he
  refine ⟨A,R,ha,hc',?_⟩
  have hf := incidence_floor hl hx he p hp (R.image Sum.inl) (by
    intro v hv
    obtain ⟨e,her,rfl⟩ := mem_image.mp hv
    exact hr e her)
  rw [sum_image (fun e _ f _ heq => Sum.inl.inj heq)] at hf
  exact hf.trans hw

#print axioms core_metric

end
end Petersen.Blocks
