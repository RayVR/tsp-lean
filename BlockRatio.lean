import CoreCharge
import AverageRepair

/-!
# A tour distribution from a price bound on the core

Each unit of connector allowance on the core gives half a unit on each arm.
On all other edges the total mean load is at most one half.
-/

namespace Petersen.Blocks
open Finset RailBridge RailBridge.Paired RailBridge.Branch FractionalCuts TSPRealTours
noncomputable section

variable {B E : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    [Fintype E] [DecidableEq E] {d : B × Fin 3 ≃ E × Bool}

def NetworkBound (d : B × Fin 3 ≃ E × Bool) (r : E ⊕ (B × Fin 8)) (t : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (l : I → List (E ⊕ (B × Fin 8))),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ (∀ i, IsTour r (l i)) ∧
    ∀ c : (E ⊕ (B × Fin 8)) → (E ⊕ (B × Fin 8)) → ℝ,
      (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, p i * pathCost c r (l i) r) ≤ t * objective c (graphPoint 4 (network d piece))

theorem network_connected (hd : Distinct d) (hc : ThreeCuts d) :
    Connected (network d piece) univ := by
  obtain ⟨_,_,_,h,_,_⟩ := lift_prices hd (frame_prices hd hc) (fun _ => 0) (fun _ => le_rfl)
  exact connected_mono h (subset_univ _)

theorem arm_bound (hd : Distinct d) (hc : ThreeCuts d) (r : E ⊕ (B × Fin 8))
    {β : ℝ} (h : CorePrices d β) :
  ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (l : I → List (E ⊕ (B × Fin 8))),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ (∀ i, IsTour r (l i)) ∧
    ∀ c : (E ⊕ (B × Fin 8)) → (E ⊕ (B × Fin 8)) → ℝ,
      (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, p i * pathCost c r (l i) r) ≤
        ∑ a, (1/2 + allowance β a) * c (network d piece a).1 (network d piece a).2 := by
  let b := Classical.choice (inferInstance : Nonempty B)
  letI : Nontrivial (E ⊕ (B × Fin 8)) := ⟨.inr (b,0),.inr (b,1),by simp⟩
  have he : EvenState (network d piece) univ := by
    have hp : Parity (network d piece) (fun _ => false) := by intro v; simp
    simpa [color] using even_color hp (network_quartic d hd hc) false
  exact complementary_tours r (network_connected hd hc) he (lift_prices hd h)

/-- The internal edges have zero connector charge.
Thus the ratio bound is strict when each distance and the allowance are positive. -/
theorem strict_tour (hd : Distinct d) (hc : ThreeCuts d) (r : E ⊕ (B × Fin 8))
    {β : ℝ} (hb : 0 < β) (h : CorePrices d β)
    (c : (E ⊕ (B × Fin 8)) → (E ⊕ (B × Fin 8)) → ℝ)
    (cs : ∀ u v, c u v = c v u) (cz : ∀ u, c u u = 0)
    (cp : ∀ u v, u ≠ v → 0 < c u v) (ct : ∀ u v w, c u w ≤ c u v + c v w) :
    ∃ l, IsTour r l ∧ pathCost c r l r < (1+β) * objective c (graphPoint 4 (network d piece)) := by
  obtain ⟨I,_,p,l,hp,hs,hl,hw⟩ := arm_bound hd hc r h
  have cn (u v) : 0 ≤ c u v := by
    rcases eq_or_ne u v with rfl|hne
    · exact (cz u).ge
    exact (cp u v hne).le
  obtain ⟨i,hi⟩ := AverageRepair.exists_le_weighted_average
    (f := fun j => pathCost c r (l j) r) hp hs
  refine ⟨_,hl i,lt_of_le_of_lt (hi.trans (hw c cs cz cn ct)) ?_⟩
  rw [graphPoint_cost _ _ _ cs,← mul_assoc,mul_sum]
  refine sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_right ?_ (cn _ _)) ?_
  · unfold allowance
    push_cast
    split <;> linarith
  let a : B × Link := (Classical.choice (inferInstance : Nonempty B),.inr 0)
  refine ⟨a,mem_univ _,mul_lt_mul_of_pos_right ?_ (cp _ _ (network_loopless d hd a))⟩
  rw [show allowance β a = 0 by rfl]
  push_cast
  linarith

theorem network_ratio (hd : Distinct d) (hc : ThreeCuts d) (r : E ⊕ (B × Fin 8))
    {β : ℝ} (hb : 0 ≤ β) (h : CorePrices d β) : NetworkBound d r (1+β) := by
  obtain ⟨I,_,p,l,hp,hs,hl,hw⟩ := arm_bound hd hc r h
  refine ⟨I,inferInstance,p,l,hp,hs,hl,?_⟩
  intro c cs cz cn ct
  apply (hw c cs cz cn ct).trans
  rw [graphPoint_cost _ _ _ cs,← mul_assoc,mul_sum]
  refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_right ?_ (cn _ _)
  unfold allowance
  push_cast
  split <;> linarith

/-- The same distribution works for all metrics on this network. -/
theorem seven_sixths (hd : Distinct d) (hc : ThreeCuts d) (r : E ⊕ (B × Fin 8)) :
    NetworkBound d r (7/6) := by
  rw [show (7:ℝ)/6 = 1+1/6 by norm_num]
  exact network_ratio hd hc r (by norm_num) (frame_prices hd hc)

/-- Each row uses one of the fifteen core edges as a connector. -/
theorem sixteen_fifteenths (r : Site) : NetworkBound incidence r (16/15) := by
  rw [show (16:ℝ)/15 = 1+1/15 by norm_num]
  exact network_ratio incidence_distinct incidence_three r (by norm_num) petersen_prices

#print axioms network_connected
#print axioms strict_tour
#print axioms arm_bound
#print axioms network_ratio
#print axioms seven_sixths
#print axioms sixteen_fifteenths

end
end Petersen.Blocks
