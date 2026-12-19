import PricedForest

/-!
# Low-cost connection from a deficit cut bound

A nonnegative weight matrix with a vertex deficit sum of two or less gives a connected edge set.
The proof sets `y = 0`, multiplies the edge weights and deficits by six, and uses
`PricedForest.priced_forest_deficit_general`.
A subtour solution then gives a connected edge set with a total cost of
`(1 - 1 / n) * objective c x` or less.
-/

namespace FractionalCuts

open Finset

private lemma cutWeight_const_mul {W : Type} [Fintype W] [DecidableEq W]
    (s : ℝ) (x : W → W → ℝ) (S : Finset W) :
    cutWeight (fun u v => s * x u v) S = s * cutWeight x S := by
  unfold cutWeight crossWeight
  simp_rw [← mul_sum]

private lemma objective_const_mul {W : Type} [Fintype W]
    (s : ℝ) (c x : W → W → ℝ) :
    objective c (fun u v => s * x u v) = s * objective c x := by
  unfold objective
  have hsum :
      (∑ u : W, ∑ v : W, c u v * (s * x u v)) =
        s * ∑ u : W, ∑ v : W, c u v * x u v := by
    rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    ring
  rw [hsum]
  ring

/-- A nonnegative weight matrix with a deficit cut bound gives a connected edge set with a total
cost of `objective c x` or less. -/
theorem deficit_connection {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (x : W → W → ℝ) (hx : ∀ i j, 0 ≤ x i j)
    (a : W → ℝ) (ha : ∑ w, a w ≤ 2)
    (hcut : ∀ S : Finset W, S.Nonempty → Sᶜ.Nonempty → 2 ≤ cutWeight x S + ∑ w ∈ S, a w)
    (c : W → W → ℝ) (hd : ∀ p q, 0 ≤ c p q) :
    ∃ T : Finset (W × W), RailBridge.Connected id T ∧
      (∑ e ∈ T, c e.1 e.2) ≤ objective c x := by
  let y : W → W → ℝ := fun _ _ => 0
  let z : W → W → ℝ := fun i j => 6 * x i j
  let deficit : W → ℝ := fun w => 6 * a w
  have hznonneg : ∀ i j, 0 ≤ z i j := fun i j => by
    dsimp only [z]
    linarith [hx i j]
  have hdeficit_sum : ∑ w : W, deficit w ≤ 12 := by
    dsimp only [deficit]
    rw [← mul_sum]
    linarith
  have hcut_scaled : ∀ A : Finset W, A.Nonempty → Aᶜ.Nonempty →
      (∀ i j, y i j = 1 → (i ∈ A ↔ j ∈ A)) →
      12 ≤ cutWeight z A + ∑ w ∈ A, deficit w := by
    intro A hAne hAcne _
    have hsum_d : ∑ w ∈ A, deficit w = 6 * ∑ w ∈ A, a w := by
      dsimp only [deficit]
      rw [← mul_sum]
    rw [cutWeight_const_mul 6 x A, hsum_d]
    linarith [hcut A hAne hAcne]
  obtain ⟨F, _, hconn, hcost⟩ :=
    PricedForest.priced_forest_deficit_general (y := y) (z := z) (c := c)
      hznonneg deficit hdeficit_sum hcut_scaled hd
  have hS : (univ.filter fun p : W × W => y p.1 p.2 = 1) = ∅ := by
    ext p
    simp [y]
  have hobj : objective c z / 6 = objective c x := by
    rw [objective_const_mul 6 c x]
    ring
  rw [hS, empty_union] at hconn
  rw [hobj] at hcost
  exact ⟨F, hconn, hcost⟩

/-- A subtour solution gives a connected edge set with a total cost of
`(1 - 1 / (Fintype.card W : ℝ)) * objective c x` or less. -/
theorem subtour_connection {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    {x : W → W → ℝ} (hx : SubtourFeasible x)
    (c : W → W → ℝ) (hd : ∀ p q, 0 ≤ c p q) :
    ∃ T : Finset (W × W), RailBridge.Connected id T ∧
      (∑ e ∈ T, c e.1 e.2) ≤ (1 - 1 / (Fintype.card W : ℝ)) * objective c x := by
  let n : ℝ := (Fintype.card W : ℝ)
  have hn_ge : (1 : ℝ) ≤ n := by
    dsimp only [n]
    exact_mod_cast Fintype.card_pos (α := W)
  have hn_pos : 0 < n := by linarith
  have hn_ne : n ≠ 0 := ne_of_gt hn_pos
  let s : ℝ := 1 - 1 / n
  have hs : 0 ≤ s := sub_nonneg.mpr ((div_le_one hn_pos).mpr hn_ge)
  let x' : W → W → ℝ := fun u v => s * x u v
  let a : W → ℝ := fun _ => 2 / n
  have hx' : ∀ i j, 0 ≤ x' i j := fun i j => mul_nonneg hs (hx.nonneg i j)
  have ha : ∑ w : W, a w ≤ 2 := by
    have hsum : ∑ _w : W, (2 / n) = 2 := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      change n * (2 / n) = 2
      exact mul_div_cancel₀ 2 hn_ne
    exact hsum.le
  have hcut : ∀ S : Finset W, S.Nonempty → Sᶜ.Nonempty →
      2 ≤ cutWeight x' S + ∑ w ∈ S, a w := by
    intro S hSne hScne
    have hSuniv : S ≠ univ := by
      intro h
      rw [h, compl_univ] at hScne
      exact hScne.ne_empty rfl
    have hcutS : 2 ≤ cutWeight x S := hx.subtour S hSne hSuniv
    have hcard : (1 : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast hSne.card_pos
    have ha_ge : 2 / n ≤ ∑ w ∈ S, a w := by
      dsimp only [a]
      rw [sum_const, nsmul_eq_mul]
      have h2n : 0 ≤ 2 / n := div_nonneg (by norm_num) hn_pos.le
      nlinarith
    have hs_cut : s * 2 ≤ s * cutWeight x S := mul_le_mul_of_nonneg_left hcutS hs
    have hlin : s * 2 + 2 / n = 2 := by
      dsimp only [s]
      ring
    calc
      (2 : ℝ) = s * 2 + 2 / n := hlin.symm
      _ ≤ s * cutWeight x S + ∑ w ∈ S, a w := add_le_add hs_cut ha_ge
      _ = cutWeight x' S + ∑ w ∈ S, a w := by rw [cutWeight_const_mul s x S]
  obtain ⟨T, hconn, hcost⟩ := deficit_connection x' hx' a ha hcut c hd
  refine ⟨T, hconn, ?_⟩
  exact hcost.trans_eq (objective_const_mul s c x)

#print axioms deficit_connection
#print axioms subtour_connection

end FractionalCuts
