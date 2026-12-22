import CoreCriterion

/-!
# A lower bound from a non-Hamiltonian core

Each set of connectors must contain an edge if the core has no Hamiltonian cycle.
Uniform edge prices give a lower bound on the factor.
For the Petersen core this lower bound equals the upper bound.
-/

namespace Petersen.Blocks
open Finset RailBridge RailBridge.Paired RailBridge.Branch FractionalCuts TSPRealTours
noncomputable section

variable {B E : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    [Fintype E] [DecidableEq E] {d : B × Fin 3 ≃ E × Bool}
    {r : E ⊕ (B × Fin 8)} {β : ℝ}

omit [Nonempty B] [Fintype B] in
private theorem connector_needed (hd : Distinct d)
    (hn : ¬ ∃ A, SpanningCycle (cable d) A)
    {A R : Finset E} (he : ∀ b, Even (A ∩ star (cable d) b).card)
    (h : Connected (cable d) (A ∪ R)) : 1 ≤ R.card := by
  by_contra! hR
  have : R = ∅ := card_eq_zero.mp (by omega)
  rw [this,union_empty] at h
  exact hn ⟨A,h,cubic_cycle hd h he⟩

omit [Nonempty B] [Fintype B] in
theorem core_price_floor (hd : Distinct d) (hn : ¬ ∃ A, SpanningCycle (cable d) A)
    (h : CorePrices d β) : 1 ≤ β * Fintype.card E := by
  obtain ⟨A,R,he,hc,hw⟩ := h (fun _ => 1) (fun _ => zero_le_one)
  have hr : (1 : ℝ) ≤ R.card := by exact_mod_cast connector_needed hd hn he hc
  exact hr.trans (by simpa using hw)

/-- For this family, factor one at positive optimal metrics forces a Hamiltonian core. -/
theorem optimal_one_iff (hd : Distinct d) (hc : ThreeCuts d)
    (r : E ⊕ (B × Fin 8)) :
    OptimalBound d r 1 ↔ ∃ A, SpanningCycle (cable d) A := by
  rw [← add_zero (1 : ℝ),optimal_bound_iff hd hc le_rfl]
  constructor
  · intro hp
    by_contra hn
    have := core_price_floor hd hn hp
    norm_num at this
  rintro ⟨A,hA⟩ w _
  exact ⟨A,∅,fun b => by rw [hA.2]; decide,by simpa using hA.1,by simp⟩

omit [Nonempty B] in
theorem OptimalBound.mono {u v : ℝ} (h : OptimalBound d r u) (huv : u ≤ v) :
    OptimalBound d r v := by
  intro c cs cz cp ct hm
  obtain ⟨l,hl,hc⟩ := h c cs cz cp ct hm
  refine ⟨l,hl,hc.trans (mul_le_mul_of_nonneg_right huv ?_)⟩
  rw [graphPoint_cost _ _ _ cs]
  apply mul_nonneg (by norm_num)
  apply sum_nonneg
  intro e _
  rcases eq_or_ne (network d piece e).1 (network d piece e).2 with he|he
  · rw [he,cz]
  exact (cp _ _ he).le

theorem optimal_floor (hd : Distinct d) (hc : ThreeCuts d)
    (hn : ¬ ∃ A, SpanningCycle (cable d) A)
    {t : ℝ} (h : OptimalBound d r t) : 1 ≤ (t-1) * Fintype.card E := by
  have ht : 1 < t := by
    by_contra! hu
    exact hn ((optimal_one_iff hd hc r).mp (h.mono hu))
  apply core_price_floor hd hn
  apply (optimal_bound_iff hd hc (sub_nonneg.mpr ht.le) r).mp
  rwa [show 1 + (t-1) = t by ring]

/-- The sharp factor at positive metrics where the half-edge point is optimal. -/
theorem petersen_optimal_iff (r : Site) (t : ℝ) :
    OptimalBound incidence r t ↔ 16/15 ≤ t := by
  constructor
  · intro h
    have hh := optimal_floor incidence_distinct incidence_three petersen_no_cycle h
    norm_num [Edge] at hh
    linarith
  exact fun h => (sixteen_fifteenths r).optimal.mono h

/-- The same sharp factor for a single distribution for all metrics. -/
theorem petersen_bound_iff (r : Site) (t : ℝ) :
    NetworkBound incidence r t ↔ 16/15 ≤ t := by
  refine ⟨fun h => (petersen_optimal_iff r t).mp h.optimal,fun ht => ?_⟩
  have hb : 0 ≤ t - 1 := by linarith
  rw [show t = 1 + (t-1) by ring,network_bound_iff incidence_distinct incidence_three hb,
    ← optimal_bound_iff incidence_distinct incidence_three hb r,petersen_optimal_iff]
  linarith

/-- The 95-vertex example attains the ratio with zero distances permitted. -/
theorem petersen_sharp (r : Site) :
    SubtourFeasible (graphPoint 4 graph) ∧
    ∃ c : Site → Site → ℝ, (∀ i j, c i j = c j i) ∧ (∀ i, c i i = 0) ∧
      (∀ i j, 0 ≤ c i j) ∧ (∀ i j k, c i k ≤ c i j + c j k) ∧
      objective c (graphPoint 4 graph) = 30 ∧
      (∀ z, SubtourFeasible z → 30 ≤ objective c z) ∧
      (∀ l, IsTour r l → 32 ≤ pathCost c r l r) ∧
      ∃ l, IsTour r l ∧ pathCost c r l r = 32 := by
  refine ⟨quartic.feasible loopless,?_⟩
  let p : Site → ℝ := Sum.elim (fun _ => 1) (fun _ => 0)
  have hp (v) : 0 ≤ p v := by cases v <;> simp [p]
  have hs : (∑ v : Site, p v) = 15 := by
    norm_num [p,Site,Edge,Fintype.sum_sum_type]
  obtain ⟨c,cs,cz,cn,ct,_,ho,hm,ht⟩ := core_metric incidence_distinct incidence_three r p hp
  rw [hs] at ho
  norm_num at ho
  have hlower (l) (h : IsTour r l) : 32 ≤ pathCost c r l r := by
    obtain ⟨A,R,he,hc,hcost⟩ := ht l h
    have hr : (1 : ℝ) ≤ R.card := by
      exact_mod_cast connector_needed incidence_distinct petersen_no_cycle he hc
    rw [hs] at hcost
    simp [p] at hcost
    linarith
  refine ⟨c,cs,cz,cn,ct,ho,fun z hz => ho ▸ hm z hz,hlower,?_⟩
  obtain ⟨I,_,q,l,hq,h₁,hl,havg⟩ := sixteen_fifteenths r
  obtain ⟨i,hi⟩ := AverageRepair.exists_le_weighted_average
    (f := fun j => pathCost c r (l j) r) hq h₁
  have hu := hi.trans (havg c cs cz cn ct)
  rw [ho] at hu
  exact ⟨l i,hl i,le_antisymm (by norm_num at hu; exact hu) (hlower _ (hl i))⟩

#print axioms petersen_sharp

#print axioms core_price_floor
#print axioms optimal_one_iff
#print axioms optimal_floor
#print axioms petersen_optimal_iff
#print axioms petersen_bound_iff

end
end Petersen.Blocks
