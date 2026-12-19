import LightFactors
import RealCheapFactor
import PricedForest
import RealRepairs

/-!
# Metric tour bounds from a residual factor weight

Let `x` be a mixture of simple two-factors.
Use nonnegative prices `z` with `z i j * (1 - x i j) ≤ τ * x i j`.
Give the cities charges with total at most twelve.
For each cut with two internal neighbors at each vertex, the prices and city charges must give twelve or more.

The costs `c i j * (1 - z i j / 3)` select a two-factor in the support.
The repair assigns zero price to edges of the two-factor.
The resulting metric tour costs at most `(1 + τ / 3) * objective c x`.
-/

namespace ResidualFactor

open Finset FractionalCuts FactorGadget RealCheapFactor TSPRealTours
open scoped BigOperators

noncomputable section

/-- A point in the two-factor hull and a residual weight with factor `τ`
give a metric tour of cost `(1 + τ / 3) * objective c x` or less. -/
theorem tour_of_residual_bound {V : Type} [Fintype V] [Nontrivial V] [DecidableEq V]
    (r : V) {x z c : V → V → ℝ}
    (hmix : x ∈ convexHull ℝ {y | TwoFactor y})
    (hz : ∀ i j, 0 ≤ z i j)
    (τ : ℝ) (hpay : ∀ i j, z i j * (1 - x i j) ≤ τ * x i j)
    (a : V → ℝ) (ha : ∑ i : V, a i ≤ 12)
    (hcut : ∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty →
      HasTwoNeighborsIn x A → HasTwoNeighborsIn x Aᶜ →
      12 ≤ cutWeight z A + ∑ i ∈ A, a i)
    (hc : ∀ i j, c i j = c j i)
    (h0 : ∀ i, c i i = 0)
    (htri : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ (1 + τ / 3) * objective c x := by
  have hcn : ∀ i j, 0 ≤ c i j := fun i j => by
    linarith [h0 i, htri i j i, hc j i]
  let d : V → V → ℝ := fun i j => c i j * (1 - z i j / 3)
  obtain ⟨y, hy, hdy, hsupp⟩ := cheap_twoFactor_of_convexHull hmix d
  let w : V → V → ℝ := fun i j => z i j * (1 - y i j)
  have hwnonneg : ∀ i j, 0 ≤ w i j := by
    intro i j
    dsimp only [w]
    rcases hy.entries i j with h | h
    · simp [h, hz i j]
    · simp [h]
  have hcut_w : ∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty →
      (∀ i j, y i j = 1 → (i ∈ A ↔ j ∈ A)) →
      12 ≤ cutWeight w A + ∑ i ∈ A, a i := by
    intro A hAne hAcne hAinv
    let b : V → Bool := fun v => decide (v ∈ A)
    have hconst : ∀ i j, y i j = 1 → b i = b j := by
      intro i j hij
      simp [b, hAinv i j hij]
    have htrue : (univ.filter fun v => b v = true) = A := by
      ext v
      simp [b]
    have hfalse : (univ.filter fun v => b v = false) = Aᶜ := by
      ext v
      simp [b]
    have hA_nb : HasTwoNeighborsIn x A := by
      rw [← htrue]
      exact side_hasTwoNeighborsIn hy hsupp hconst true
    have hAc_nb : HasTwoNeighborsIn x Aᶜ := by
      rw [← hfalse]
      exact side_hasTwoNeighborsIn hy hsupp hconst false
    have hcw : cutWeight w A = cutWeight z A := by
      unfold cutWeight crossWeight
      refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
      have hjnot : j ∉ A := mem_compl.mp hj
      have hy0 : y i j = 0 := by
        rcases hy.entries i j with h | h
        · exact h
        · exact False.elim (hjnot ((hAinv i j h).mp hi))
      simp [w, hy0]
    rw [hcw]
    exact hcut A hAne hAcne hA_nb hAc_nb
  obtain ⟨F, _, hconn, hFcost⟩ :=
    PricedForest.priced_forest_deficit_general hwnonneg a ha hcut_w hcn
  obtain ⟨l, hl, htour⟩ := RealRepairs.tour_of_twoFactor_and_repair r hy hconn
  refine ⟨l, hl, ?_⟩
  have hpath := htour c hc h0 htri
  have hshift : objective c y + objective c w / 3 = objective d y + objective c z / 3 := by
    unfold objective
    dsimp only [d, w]
    have hsum :
        (∑ i : V, ∑ j : V, c i j * y i j) +
            (1 / 3 : ℝ) * ∑ i : V, ∑ j : V, c i j * (z i j * (1 - y i j)) =
          (∑ i : V, ∑ j : V, c i j * (1 - z i j / 3) * y i j) +
            (1 / 3 : ℝ) * ∑ i : V, ∑ j : V, c i j * z i j := by
      simp_rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      ring
    linarith
  have hbound : objective d x + objective c z / 3 ≤ (1 + τ / 3) * objective c x := by
    unfold objective
    dsimp only [d]
    have hsum :
        (∑ i : V, ∑ j : V, c i j * (1 - z i j / 3) * x i j) +
            (1 / 3 : ℝ) * ∑ i : V, ∑ j : V, c i j * z i j ≤
          (1 + τ / 3) * ∑ i : V, ∑ j : V, c i j * x i j := by
      simp_rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      have hmul : (1 / 3 : ℝ) * c i j * (z i j * (1 - x i j)) ≤
          (1 / 3 : ℝ) * c i j * (τ * x i j) :=
        mul_le_mul_of_nonneg_left (hpay i j) (mul_nonneg (by norm_num) (hcn i j))
      linear_combination hmul
    linear_combination (1 / 2 : ℝ) * hsum
  linarith

/-- The cut and price bounds give a metric tour of cost `(4 / 3) * objective c x` or less. -/
theorem tour_of_residual_factor {V : Type} [Fintype V] [Nontrivial V] [DecidableEq V]
    (r : V) {x z c : V → V → ℝ}
    (hmix : x ∈ convexHull ℝ {y | TwoFactor y})
    (hz : ∀ i j, 0 ≤ z i j)
    (hpay : ∀ i j, z i j * (1 - x i j) ≤ x i j)
    (a : V → ℝ) (ha : ∑ i : V, a i ≤ 12)
    (hcut : ∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty →
      HasTwoNeighborsIn x A → HasTwoNeighborsIn x Aᶜ →
      12 ≤ cutWeight z A + ∑ i ∈ A, a i)
    (hc : ∀ i j, c i j = c j i)
    (h0 : ∀ i, c i i = 0)
    (htri : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ (4 / 3 : ℝ) * objective c x := by
  have h := tour_of_residual_bound r hmix hz 1 (fun i j => by simpa using hpay i j)
    a ha hcut hc h0 htri
  norm_num at h
  exact h

/-- A subtour-feasible point with entries `≤ 2 / 3` and the ratio cut bound
gives a metric tour of cost `(4 / 3) * objective c x` or less. -/
theorem tour_of_light_subtour {V : Type} [Fintype V] [Nontrivial V] [DecidableEq V]
    (r : V) {x c : V → V → ℝ}
    (hx : SubtourFeasible x)
    (hlight : ∀ i j, x i j ≤ 2 / 3)
    (a : V → ℝ) (ha : ∑ i : V, a i ≤ 12)
    (hcut : ∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty →
      HasTwoNeighborsIn x A → HasTwoNeighborsIn x Aᶜ →
      12 ≤ cutWeight (fun i j => x i j / (1 - x i j)) A + ∑ i ∈ A, a i)
    (hc : ∀ i j, c i j = c j i)
    (h0 : ∀ i, c i i = 0)
    (htri : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ (4 / 3 : ℝ) * objective c x := by
  have hz : ∀ i j, 0 ≤ x i j / (1 - x i j) := fun i j =>
    div_nonneg (hx.nonneg i j) (by linarith [hlight i j])
  have hpay : ∀ i j, x i j / (1 - x i j) * (1 - x i j) ≤ x i j := by
    intro i j
    have hne : 1 - x i j ≠ 0 := by linarith [hlight i j]
    rw [div_mul_cancel₀ _ hne]
  exact tour_of_residual_factor r (light_two_factors hx hlight) hz hpay a ha hcut hc h0 htri

/-- A `HalfCuts.Feasible` point on three or more cities with the deficit cut bound
gives a metric tour of cost `(4 / 3) * objective c x` or less. -/
theorem tour_of_halfCuts_residual_factor {V : Type} [Fintype V] [DecidableEq V]
    (r : V) {x z c : V → V → ℝ}
    (hx : HalfCuts.Feasible x)
    (hn : 3 ≤ Fintype.card V)
    (hz : ∀ i j, 0 ≤ z i j)
    (hpay : ∀ i j, z i j * (1 - x i j) ≤ x i j)
    (a : V → ℝ) (ha : ∑ i : V, a i ≤ 12)
    (hcut : ∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty →
      HasTwoNeighborsIn x A → HasTwoNeighborsIn x Aᶜ →
      12 ≤ cutWeight z A + ∑ i ∈ A, a i)
    (hc : ∀ i j, c i j = c j i)
    (h0 : ∀ i, c i i = 0)
    (htri : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤ (4 / 3 : ℝ) * objective c x := by
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact tour_of_residual_factor r (hx.two_factors hn) hz hpay a ha hcut hc h0 htri

/-- Long cuts of size `m` or more with residual weight `12` or more
give a metric tour of ratio `4 / 3 - m / (3 * n)` or less. -/
theorem tour_of_long_residual {V : Type} [Fintype V] [Nontrivial V] [DecidableEq V]
    (r : V) {x c : V → V → ℝ}
    (hx : SubtourFeasible x)
    (hlight : ∀ i j, x i j ≤ 2 / 3)
    (m : ℕ) (hm : m ≤ Fintype.card V)
    (hcut : ∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty →
      HasTwoNeighborsIn x A → HasTwoNeighborsIn x Aᶜ →
      m ≤ A.card ∧ 12 ≤ cutWeight (fun i j => x i j / (1 - x i j)) A)
    (hc : ∀ i j, c i j = c j i)
    (h0 : ∀ i, c i i = 0)
    (htri : ∀ i j k, c i k ≤ c i j + c j k) :
    ∃ l, IsTour r l ∧
      pathCost c r l r ≤ (4 / 3 - (m : ℝ) / (3 * Fintype.card V)) * objective c x := by
  let n : ℝ := Fintype.card V
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : n ≠ 0 := ne_of_gt hn_pos
  let τ : ℝ := 1 - (m : ℝ) / n
  have hτ_nonneg : 0 ≤ τ := by
    dsimp only [τ]
    have hmR : (m : ℝ) ≤ n := Nat.cast_le.mpr hm
    rw [sub_nonneg, div_le_one hn_pos]
    exact hmR
  let z₀ : V → V → ℝ := fun i j => x i j / (1 - x i j)
  let z : V → V → ℝ := fun i j => τ * z₀ i j
  have hz : ∀ i j, 0 ≤ z i j := fun i j =>
    mul_nonneg hτ_nonneg (div_nonneg (hx.nonneg i j) (by linarith [hlight i j]))
  have hpay : ∀ i j, z i j * (1 - x i j) ≤ τ * x i j := by
    intro i j
    dsimp only [z, z₀]
    have hne : 1 - x i j ≠ 0 := by linarith [hlight i j]
    rw [mul_assoc, div_mul_cancel₀ _ hne]
  let a : V → ℝ := fun _ => 12 / n
  have ha : ∑ i : V, a i ≤ 12 := by
    have hsum : (∑ i : V, a i) = 12 := by
      dsimp only [a]
      rw [sum_const, card_univ, nsmul_eq_mul]
      exact mul_div_cancel₀ 12 hn_ne
    linarith
  have hcut_z : ∀ A : Finset V, A.Nonempty → Aᶜ.Nonempty →
      HasTwoNeighborsIn x A → HasTwoNeighborsIn x Aᶜ →
      12 ≤ cutWeight z A + ∑ i ∈ A, a i := by
    intro A hAne hAcne hA hAc
    obtain ⟨hmA, hcA⟩ := hcut A hAne hAcne hA hAc
    have hcw : cutWeight z A = τ * cutWeight z₀ A := by
      unfold cutWeight crossWeight
      dsimp only [z]
      simp_rw [← mul_sum]
    have hscaled : 12 * τ ≤ cutWeight z A := by
      rw [hcw, mul_comm 12 τ]
      exact mul_le_mul_of_nonneg_left hcA hτ_nonneg
    have hcharge : (m : ℝ) * (12 / n) ≤ ∑ i ∈ A, a i := by
      dsimp only [a]
      rw [sum_const, nsmul_eq_mul]
      have hmAR : (m : ℝ) ≤ (A.card : ℝ) := Nat.cast_le.mpr hmA
      exact mul_le_mul_of_nonneg_right hmAR (div_nonneg (by norm_num) hn_pos.le)
    have hsum12 : 12 * τ + (m : ℝ) * (12 / n) = 12 := by
      dsimp only [τ]
      ring
    rw [← hsum12]
    exact add_le_add hscaled hcharge
  obtain ⟨l, hl, hcost⟩ := tour_of_residual_bound r (light_two_factors hx hlight)
    hz τ hpay a ha hcut_z hc h0 htri
  have hratio : 1 + τ / 3 = 4 / 3 - (m : ℝ) / (3 * Fintype.card V) := by
    dsimp only [τ, n]
    field_simp [hn_ne]
    ring
  rw [hratio] at hcost
  exact ⟨l, hl, hcost⟩

#print axioms tour_of_residual_bound
#print axioms tour_of_residual_factor
#print axioms tour_of_light_subtour
#print axioms tour_of_halfCuts_residual_factor
#print axioms tour_of_long_residual

end

end ResidualFactor
