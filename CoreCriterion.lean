import CoreMetric

/-!
# Exact price test for a network

A bound for each positive metric at which the half-edge point is optimal suffices.
One fixed distribution then gives the same factor for all metrics.
The proof prices the shared vertices and adds a small positive price to each vertex.
-/

namespace Petersen.Blocks
open Finset RailBridge RailBridge.Paired RailBridge.Branch FractionalCuts TSPRealTours
noncomputable section

variable {B E : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    [Fintype E] [DecidableEq E] {d : B × Fin 3 ≃ E × Bool}
    {r : E ⊕ (B × Fin 8)} {t β : ℝ}

def OptimalBound (d : B × Fin 3 ≃ E × Bool) (r : E ⊕ (B × Fin 8)) (t : ℝ) : Prop :=
  ∀ c : (E ⊕ (B × Fin 8)) → (E ⊕ (B × Fin 8)) → ℝ,
    (∀ i j, c i j = c j i) → (∀ i, c i i = 0) → (∀ i j, i ≠ j → 0 < c i j) →
    (∀ i j k, c i k ≤ c i j + c j k) →
    (∀ z, SubtourFeasible z → objective c (graphPoint 4 (network d piece)) ≤ objective c z) →
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ t * objective c (graphPoint 4 (network d piece))

omit [Nonempty B] in
theorem NetworkBound.optimal (h : NetworkBound d r t) : OptimalBound d r t := by
  obtain ⟨I,_,p,l,hp,hs,hl,hm⟩ := h
  intro c cs cz cp ct _
  have cn (u v) : 0 ≤ c u v := by
    rcases eq_or_ne u v with rfl|h
    · exact (cz u).ge
    exact (cp u v h).le
  obtain ⟨i,hi⟩ := AverageRepair.exists_le_weighted_average
    (f := fun j => pathCost c r (l j) r) hp hs
  exact ⟨l i,hl i,hi.trans (hm c cs cz cn ct)⟩

private theorem price_with_shift (hd : Distinct d) (hc : ThreeCuts d)
    (h : OptimalBound d r (1+β)) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ A R : Finset E, (∀ b, Even (A ∩ star (cable d) b).card) ∧
      Connected (cable d) (A ∪ R) ∧
      (∑ e ∈ R, w e) ≤ β * ((∑ e, w e) + Fintype.card (E ⊕ (B × Fin 8)) * δ) := by
  let p : E ⊕ (B × Fin 8) → ℝ := fun v => Sum.elim w (fun _ => 0) v + δ
  have hp (v) : 0 < p v := by
    cases v with
    | inl e => exact add_pos_of_nonneg_of_pos (hw e) hδ
    | inr a => exact add_pos_of_nonneg_of_pos le_rfl hδ
  obtain ⟨c,cs,cz,_,ct,cp,ho,hm,hc'⟩ := core_metric hd hc r p (fun v => (hp v).le)
  obtain ⟨l,hl,hcost⟩ := h c cs cz (fun u v hv => (add_pos (hp u) (hp v)).trans_le (cp u v hv)) ct hm
  obtain ⟨A,R,he,hconn,hR⟩ := hc' l hl
  refine ⟨A,R,he,hconn,?_⟩
  have hsum : (∑ v, p v) = (∑ e, w e) + Fintype.card (E ⊕ (B × Fin 8)) * δ := by
    simp only [p,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
    simp [Fintype.sum_sum_type]
  have hs : (∑ e ∈ R, w e) ≤ ∑ e ∈ R, p (.inl e) :=
    sum_le_sum fun e _ => le_add_of_nonneg_right hδ.le
  rw [ho] at hcost
  rw [← hsum]
  linarith

theorem OptimalBound.prices (hd : Distinct d) (hc : ThreeCuts d) (hb : 0 ≤ β)
    (h : OptimalBound d r (1+β)) : CorePrices d β := by
  classical
  intro w hw
  let S := univ.filter fun R : Finset E => ∃ A : Finset E,
    (∀ b, Even (A ∩ star (cable d) b).card) ∧ Connected (cable d) (A ∪ R)
  have hn : S.Nonempty := by
    obtain ⟨A,R,he,hc',_⟩ := price_with_shift hd hc h w hw 1 one_pos
    exact ⟨R,mem_filter.mpr ⟨mem_univ _,A,he,hc'⟩⟩
  obtain ⟨R,hR,hm⟩ := exists_min_image S (fun Y => ∑ e ∈ Y, w e) hn
  obtain ⟨A,he,hc'⟩ := (mem_filter.mp hR).2
  refine ⟨A,R,he,hc',?_⟩
  by_contra! hgap
  let n : ℝ := Fintype.card (E ⊕ (B × Fin 8))
  let δ := ((∑ e ∈ R, w e) - β * ∑ e, w e) / (β * n + 1)
  have hn' : 0 ≤ n := Nat.cast_nonneg _
  have hden : 0 < β * n + 1 := by positivity
  have hδ : 0 < δ := div_pos (sub_pos.mpr hgap) hden
  have heq : δ * (β * n + 1) = (∑ e ∈ R, w e) - β * ∑ e, w e :=
    div_mul_cancel₀ _ hden.ne'
  obtain ⟨A',R',he',hc'',hp⟩ := price_with_shift hd hc h w hw δ hδ
  have hlow := (hm R' (mem_filter.mpr ⟨mem_univ _,A',he',hc''⟩)).trans hp
  change (∑ e ∈ R, w e) ≤ β * ((∑ e, w e) + n * δ) at hlow
  linarith

theorem network_bound_iff (hd : Distinct d) (hc : ThreeCuts d) (hb : 0 ≤ β)
    (r : E ⊕ (B × Fin 8)) :
    NetworkBound d r (1+β) ↔ CorePrices d β :=
  ⟨fun h => h.optimal.prices hd hc hb,network_ratio hd hc r hb⟩

theorem optimal_bound_iff (hd : Distinct d) (hc : ThreeCuts d) (hb : 0 ≤ β)
    (r : E ⊕ (B × Fin 8)) :
    OptimalBound d r (1+β) ↔ CorePrices d β :=
  ⟨fun h => h.prices hd hc hb,fun h => (network_ratio hd hc r hb h).optimal⟩

#print axioms network_bound_iff
#print axioms optimal_bound_iff

end
end Petersen.Blocks
