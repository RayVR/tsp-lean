import GirthTours.Expanders

/-!
# One girth threshold for all even degrees

Keep the expansion constant fixed. For each positive tolerance
a common lower bound on girth suffices at every degree at least four.
-/

namespace RailBridge.GirthTours
open Finset Uniform FactorSwap
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {A U : Finset V} {d L r K : ℕ}

open scoped Classical

open TSPRealTours FractionalCuts

/-- At girth six a linear degree threshold suffices for a strict bound. -/
theorem girth_six [Nontrivial V]
    (hl : ∀ e, (g e).1 ≠ (g e).2)
    (hd : ∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 2*d * ∑ v, q v)
    (hg : Girth g 6) (hd' : 2 ≤ d)
    (hk : 12*K ≤ d+3)
    (hx : Layers.Expands g K)
    (hc : ∀ f : V → Bool, PathSubtour.Nonconstant f → 2*d ≤ boundary g f)
    (o : V) :
    SubtourFeasible (graphPoint (2*d) g) ∧
    ∃ a : Fin (Fintype.card V * 6) × Fin d → List V, (∀ i, IsTour o (a i)) ∧
      ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
      (∀ u v, 0 ≤ c u v) → (∀ u v w, c u w ≤ c u v + c v w) →
      (∑ i, pathCost c o (a i) o) / ((Fintype.card V : ℝ) * 6 * d) ≤
        (4 / 3 - 2 / (Fintype.card V : ℝ)) * objective c (graphPoint (2*d) g) := by
  have h : K * (2 * 6 * (d - 1)) ≤ d ^ 2 + 2 * (∑ j ∈ range 2, d ^ j) := by
    rw [show (2:ℕ)*6=12 by decide,← mul_assoc]
    apply (Nat.mul_le_mul_right _ (show K*12 ≤ d+3 by omega)).trans
    simp only [sum_range_succ,sum_range_zero,pow_zero,pow_one]
    have he : d - 1 + 1 = d := by omega
    nlinarith [congrArg (fun x => (d+3)*x) he]
  obtain ⟨hp,ht,_⟩ := expander_tours hl hd hg (by decide) hd' (by decide) h hx hc o
  refine ⟨hp,?_⟩
  simpa only [Nat.cast_ofNat,show (1 + 2 / 6 : ℝ) = 4 / 3 by norm_num] using ht

#print axioms girth_six

private theorem growth_rate (hd : 2 ≤ d) (hr : 2 ≤ r) :
    2 ^ r * (d - 1) ≤ d ^ r := by
  have hs : 2 ^ 2 * (d - 1) ≤ d ^ 2 := by
    have he : d - 1 + 1 = d := by omega
    zify at he ⊢
    nlinarith [sq_nonneg ((d : ℤ) - 2)]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [pow_add,pow_add,mul_right_comm]
  exact Nat.mul_le_mul hs (Nat.pow_le_pow_left hd _)

private theorem growth_square (hr : 4 ≤ r) : r ^ 2 ≤ 2 ^ r := by
  induction r,hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    rw [pow_succ 2]
    nlinarith

theorem common_girth (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L r : ℕ, 3 ≤ L ∧ 2*r < L ∧ 2 / (L : ℝ) ≤ ε ∧
      ∀ d : ℕ, 2 ≤ d → K * (2 * L * (d-1)) ≤ d ^ r := by
  obtain ⟨t,ht⟩ := exists_nat_gt (2 / ε)
  let r := t + 6*K + 4
  have hr : 4 ≤ r := by unfold r; omega
  refine ⟨2*r+1,r,by omega,by omega,?_,?_⟩
  · have ht' : (t : ℝ) ≤ ((2*r+1 : ℕ) : ℝ) := by exact_mod_cast (show t ≤ 2*r+1 by unfold r; omega)
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ hε).mp (ht.le.trans ht')
  · intro d hd
    have ha : 2*(2*r+1) ≤ 6*r := by omega
    have hb : K * (2*(2*r+1)) ≤ r ^ 2 := calc
      _ ≤ K * (6*r) := Nat.mul_le_mul_left K ha
      _ = (6*K) * r := by ring
      _ ≤ r * r := Nat.mul_le_mul_right _ (by unfold r; omega)
      _ = _ := (sq _).symm
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (hb.trans (growth_square hr))).trans (growth_rate hd (by omega))

theorem near_one (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, 3 ≤ L ∧
    ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nontrivial V]
      {g : E → V × V} {d : ℕ},
    (∀ e, (g e).1 ≠ (g e).2) →
    (∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 2*d * ∑ v, q v) →
    Girth g L → 2 ≤ d → Layers.Expands g K →
    (∀ f : V → Bool, PathSubtour.Nonconstant f → 2*d ≤ boundary g f) → ∀ o : V,
    SubtourFeasible (graphPoint (2*d) g) ∧
    ∃ a : Fin (Fintype.card V * L) × Fin d → List V, (∀ i, IsTour o (a i)) ∧
      ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
      (∀ u v, 0 ≤ c u v) → (∀ u v w, c u w ≤ c u v + c v w) →
      (∑ i, pathCost c o (a i) o) / ((Fintype.card V : ℝ) * L * d) ≤
        (1 + ε) * objective c (graphPoint (2*d) g) := by
  obtain ⟨L,r,hL,hr,hε',hk⟩ := common_girth K hε
  refine ⟨L,hL,?_⟩
  intro V E _ _ _ _ _ g d hl hd hg hd' hx hc o
  obtain ⟨hp,⟨a,ha,ha'⟩,_⟩ := expander_tours hl hd hg hL hd' hr
    ((hk d hd').trans (Nat.le_add_right _ _)) hx hc o
  refine ⟨hp,a,ha,?_⟩
  intro c hsym hz hpos ht
  apply (ha' c hsym hz hpos ht).trans
  apply mul_le_mul_of_nonneg_right
  · exact (sub_le_self _ (by positivity)).trans (add_le_add_left hε' _)
  · rw [graphPoint_cost _ _ c hsym]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => hpos _ _)

#print axioms near_one

end
end RailBridge.GirthTours
