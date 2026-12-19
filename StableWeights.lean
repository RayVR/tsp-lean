import GraphCharge
import ResidualBound

/-!
# Metric tour bounds for real subtour points on 4-regular graphs

Let `H` be a simple graph of degree four with the cut condition on `n ≥ 6` vertices.
Each edge has weight from `t` to `2 / 3`, where `t > 0`.
All other entries are zero.
A price of `1 - 6 / n` on each edge and a charge of `12 / n` at each city give the bound.
-/

namespace StableWeights

open Finset FractionalCuts FactorGadget CutParityLaw RealCheapFactor
open ResidualFactor GraphCharge TSPRealTours
open scoped BigOperators

noncomputable section

section SupportCuts

variable {V : Type}

/-- Support neighbors of `x` are also neighbors in `H`. -/
theorem hasTwoNeighborsIn_halfGraphPoint_of_support {H : SimpleGraph V} [DecidableRel H.Adj]
    {x : V → V → ℝ} (hzero : ∀ i j, ¬ H.Adj i j → x i j = 0) {S : Finset V}
    (hS : HasTwoNeighborsIn x S) :
    HasTwoNeighborsIn (halfGraphPoint H) S := by
  intro u hu
  obtain ⟨v, hv, w, hw, hvu, hwu, hvw, hxv, hxw⟩ := hS u hu
  have hadjv : H.Adj u v := by
    by_contra h
    exact hxv (hzero u v h)
  have hadjw : H.Adj u w := by
    by_contra h
    exact hxw (hzero u w h)
  exact ⟨v, hv, w, hw, hvu, hwu, hvw,
    (halfGraphPoint_ne_zero_iff_adj u v).mpr hadjv,
    (halfGraphPoint_ne_zero_iff_adj u w).mpr hadjw⟩

variable [Fintype V] [DecidableEq V]

/-- On a 4-regular graph with a nonempty vertex set, a lower bound `t` on each edge
of a `SubtourFeasible` table obeys `t ≤ 1 / 2`. -/
theorem lower_bound_le_half [Nonempty V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hreg : H.IsRegularOfDegree 4) {x : V → V → ℝ} (hx : SubtourFeasible x)
    {t : ℝ} (hlower : ∀ i j, H.Adj i j → t ≤ x i j) :
    t ≤ 1 / 2 := by
  obtain ⟨u⟩ := ‹Nonempty V›
  have hdeg : (H.neighborFinset u).card = 4 := by
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using hreg u
  have hle1 : 4 * t ≤ ∑ v ∈ H.neighborFinset u, x u v := by
    calc
      4 * t = ((H.neighborFinset u).card : ℝ) * t := by rw [hdeg]; norm_num
      _ = ∑ _v ∈ H.neighborFinset u, t := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ H.neighborFinset u, x u v :=
        sum_le_sum fun v hv => hlower u v ((SimpleGraph.mem_neighborFinset H u v).mp hv)
  have hle2 : ∑ v ∈ H.neighborFinset u, x u v ≤ ∑ v : V, x u v :=
    sum_le_univ_sum_of_nonneg fun v => hx.nonneg u v
  have hrow : ∑ v : V, x u v = 2 := hx.row_sum u
  linarith

/-- Each cut in the test has six or more cities on each side and twelve or more edges. -/
theorem cut_charge_bound_of_support {H : SimpleGraph V} [DecidableRel H.Adj]
    (hreg : H.IsRegularOfDegree 4)
    (hlong : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      12 ≤ ((S ×ˢ Sᶜ).filter fun p => H.Adj p.1 p.2).card ∨
      2 * S.card < ((S ×ˢ Sᶜ).filter fun p => H.Adj p.1 p.2).card ∨
      2 * Sᶜ.card < ((S ×ˢ Sᶜ).filter fun p => H.Adj p.1 p.2).card)
    {x : V → V → ℝ} (hzero : ∀ i j, ¬ H.Adj i j → x i j = 0)
    (A : Finset V) (hA : A.Nonempty) (hAc : Aᶜ.Nonempty)
    (hNA : HasTwoNeighborsIn x A) (hNAc : HasTwoNeighborsIn x Aᶜ) :
    6 ≤ A.card ∧ 12 ≤ cutWeight (fun i j => 2 * halfGraphPoint H i j) A := by
  have hNA_H : HasTwoNeighborsIn (halfGraphPoint H) A :=
    hasTwoNeighborsIn_halfGraphPoint_of_support hzero hNA
  have hNAc_H : HasTwoNeighborsIn (halfGraphPoint H) Aᶜ :=
    hasTwoNeighborsIn_halfGraphPoint_of_support hzero hNAc
  obtain ⟨hcard, hprice⟩ := four_regular_charge_bound hreg hlong A hA hAc hNA_H hNAc_H
  refine ⟨hcard, ?_⟩
  have heq :
      cutWeight (fun i j => 2 * halfGraphPoint H i j) A =
        cutWeight (fun i j => halfGraphPoint H i j / (1 - halfGraphPoint H i j)) A := by
    unfold cutWeight crossWeight
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    exact (halfGraphPoint_price_eq_two_mul H i j).symm
  rw [heq]
  exact hprice

end SupportCuts

section TourBounds

variable {V : Type} [Fintype V] [Nontrivial V] [DecidableEq V]

/-- A positive lower bound on edge weights gives a metric tour bound for real subtour points. -/
theorem tour_of_stable_weights (r : V) {H : SimpleGraph V} [DecidableRel H.Adj]
    (hreg : H.IsRegularOfDegree 4)
    (hlong : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      12 ≤ ((S ×ˢ Sᶜ).filter fun p => H.Adj p.1 p.2).card ∨
      2 * S.card < ((S ×ˢ Sᶜ).filter fun p => H.Adj p.1 p.2).card ∨
      2 * Sᶜ.card < ((S ×ˢ Sᶜ).filter fun p => H.Adj p.1 p.2).card)
    (hn : 6 ≤ Fintype.card V)
    {t : ℝ} (ht_pos : 0 < t)
    {x c : V → V → ℝ}
    (hx : SubtourFeasible x)
    (hlight : ∀ i j, x i j ≤ 2 / 3)
    (hzero : ∀ i j, ¬ H.Adj i j → x i j = 0)
    (hlower : ∀ i j, H.Adj i j → t ≤ x i j)
    (hc : ∀ i j, c i j = c j i)
    (h0 : ∀ i, c i i = 0)
    (htri : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧
      pathCost c r l r ≤
        (1 + (((Fintype.card V : ℝ) - 6) * (1 - t)) / (3 * (Fintype.card V : ℝ) * t)) *
          objective c x := by
  let n : ℝ := Fintype.card V
  have hn6 : (6 : ℝ) ≤ n := by
    dsimp only [n]
    exact_mod_cast hn
  have hn_pos : 0 < n := by linarith
  have hn_ne : n ≠ 0 := ne_of_gt hn_pos
  have ht_ne : t ≠ 0 := ne_of_gt ht_pos
  have hscale_nonneg : 0 ≤ 1 - 6 / n := by
    rw [sub_nonneg, div_le_one hn_pos]
    exact hn6
  let τ : ℝ := (n - 6) * (1 - t) / (n * t)
  let z : V → V → ℝ := fun i j => 2 * (1 - 6 / n) * halfGraphPoint H i j
  have hz : ∀ i j, 0 ≤ z i j := by
    intro i j
    dsimp only [z]
    have hhalf : 0 ≤ halfGraphPoint H i j := by
      unfold halfGraphPoint
      split_ifs <;> norm_num
    exact mul_nonneg (mul_nonneg (by norm_num) hscale_nonneg) hhalf
  have hpay : ∀ i j, z i j * (1 - x i j) ≤ τ * x i j := by
    intro i j
    by_cases hadj : H.Adj i j
    · have hhalf : halfGraphPoint H i j = 1 / 2 := by simp [halfGraphPoint, hadj]
      have hxge : t ≤ x i j := hlower i j hadj
      have hdiff :
          τ * x i j - z i j * (1 - x i j) =
            (n - 6) * (x i j - t) / (n * t) := by
        dsimp only [τ, z]
        rw [hhalf]
        field_simp [hn_ne, ht_ne]
        ring
      have hnonneg : 0 ≤ (n - 6) * (x i j - t) / (n * t) :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_pos hn_pos ht_pos).le
      linarith
    · have hhalf : halfGraphPoint H i j = 0 := by simp [halfGraphPoint, hadj]
      have hx0 : x i j = 0 := hzero i j hadj
      simp [z, hhalf, hx0]
  let a : V → ℝ := fun _ => 12 / n
  have ha : ∑ i : V, a i ≤ 12 := by
    have hsum : (∑ i : V, a i) = 12 := by
      dsimp only [a]
      rw [sum_const, card_univ, nsmul_eq_mul]
      exact mul_div_cancel₀ 12 hn_ne
    linarith
  have hcut : ∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty →
      HasTwoNeighborsIn x A → HasTwoNeighborsIn x Aᶜ →
      12 ≤ cutWeight z A + ∑ i ∈ A, a i := by
    intro A hAne hAcne hNA hNAc
    obtain ⟨hcard, htwo⟩ := cut_charge_bound_of_support hreg hlong hzero A hAne hAcne hNA hNAc
    have hcw : cutWeight z A = (1 - 6 / n) * cutWeight (fun i j => 2 * halfGraphPoint H i j) A := by
      unfold cutWeight crossWeight
      dsimp only [z]
      simp_rw [← mul_sum]
      ring
    have hscaled : 12 * (1 - 6 / n) ≤ cutWeight z A := by
      rw [hcw, mul_comm 12 (1 - 6 / n)]
      exact mul_le_mul_of_nonneg_left htwo hscale_nonneg
    have hcharge : 6 * (12 / n) ≤ ∑ i ∈ A, a i := by
      dsimp only [a]
      rw [sum_const, nsmul_eq_mul]
      have hcardR : (6 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hcard
      exact mul_le_mul_of_nonneg_right hcardR (div_nonneg (by norm_num) hn_pos.le)
    have hsum12 : 12 * (1 - 6 / n) + 6 * (12 / n) = 12 := by
      ring
    linarith
  obtain ⟨l, hl, hcost⟩ := tour_of_residual_bound r (light_two_factors hx hlight)
    hz τ hpay a ha hcut hc h0 htri
  have hratio : 1 + τ / 3 = 1 + ((n - 6) * (1 - t)) / (3 * n * t) := by
    dsimp only [τ]
    field_simp [hn_ne, ht_ne]
    ring
  rw [hratio] at hcost
  exact ⟨l, hl, hcost⟩

/-- If `6 ≤ n`, `0 < t`, and `(n - 6) / (2 * n - 6) ≤ t`, then the tour factor is `4 / 3`
or less. -/
theorem factor_le_four_thirds {n t : ℝ} (hn : 6 ≤ n) (ht_pos : 0 < t)
    (ht_ge : (n - 6) / (2 * n - 6) ≤ t) :
    1 + ((n - 6) * (1 - t)) / (3 * n * t) ≤ 4 / 3 := by
  have hn_pos : 0 < n := by linarith
  have hn_ne : n ≠ 0 := ne_of_gt hn_pos
  have ht_ne : t ≠ 0 := ne_of_gt ht_pos
  have hden_pos : 0 < 2 * n - 6 := by linarith
  have hmul : n - 6 ≤ t * (2 * n - 6) := (div_le_iff₀ hden_pos).mp ht_ge
  have hdiff :
      (4 / 3 : ℝ) - (1 + ((n - 6) * (1 - t)) / (3 * n * t)) =
        (t * (2 * n - 6) - (n - 6)) / (3 * n * t) := by
    field_simp [hn_ne, ht_ne]
    ring
  have hnonneg : 0 ≤ (t * (2 * n - 6) - (n - 6)) / (3 * n * t) :=
    div_nonneg (by linarith) (by positivity)
  linarith

/-- If `(n - 6) / (2 * n - 6) ≤ t`, then a real `SubtourFeasible` table on `H`
gives a metric tour of cost `(4 / 3) * objective c x` or less. -/
theorem tour_four_thirds_of_stable_weights (r : V) {H : SimpleGraph V} [DecidableRel H.Adj]
    (hreg : H.IsRegularOfDegree 4)
    (hlong : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      12 ≤ ((S ×ˢ Sᶜ).filter fun p => H.Adj p.1 p.2).card ∨
      2 * S.card < ((S ×ˢ Sᶜ).filter fun p => H.Adj p.1 p.2).card ∨
      2 * Sᶜ.card < ((S ×ˢ Sᶜ).filter fun p => H.Adj p.1 p.2).card)
    (hn : 6 ≤ Fintype.card V)
    {t : ℝ} (ht_pos : 0 < t)
    (ht_ge : ((Fintype.card V : ℝ) - 6) / (2 * (Fintype.card V : ℝ) - 6) ≤ t)
    {x c : V → V → ℝ}
    (hx : SubtourFeasible x)
    (hlight : ∀ i j, x i j ≤ 2 / 3)
    (hzero : ∀ i j, ¬ H.Adj i j → x i j = 0)
    (hlower : ∀ i j, H.Adj i j → t ≤ x i j)
    (hc : ∀ i j, c i j = c j i)
    (h0 : ∀ i, c i i = 0)
    (htri : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ (4 / 3 : ℝ) * objective c x := by
  obtain ⟨l, hl, hcost⟩ :=
    tour_of_stable_weights r hreg hlong hn ht_pos hx hlight hzero hlower hc h0 htri
  have hn6 : (6 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hfac :
      1 + (((Fintype.card V : ℝ) - 6) * (1 - t)) / (3 * (Fintype.card V : ℝ) * t) ≤ 4 / 3 :=
    factor_le_four_thirds hn6 ht_pos ht_ge
  have hcn : ∀ i j, 0 ≤ c i j := fun i j => by
    linarith [h0 i, htri i j i, hc j i]
  have hobj_nonneg : 0 ≤ objective c x := by
    unfold objective
    exact mul_nonneg (by norm_num)
      (sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hcn i j) (hx.nonneg i j))
  exact ⟨l, hl, hcost.trans (mul_le_mul_of_nonneg_right hfac hobj_nonneg)⟩

end TourBounds

#print axioms hasTwoNeighborsIn_halfGraphPoint_of_support
#print axioms lower_bound_le_half
#print axioms cut_charge_bound_of_support
#print axioms tour_of_stable_weights
#print axioms factor_le_four_thirds
#print axioms tour_four_thirds_of_stable_weights

end

end StableWeights
