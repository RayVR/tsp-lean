import CutObjectives
import ThirdConnection

/-!
# A low-cost connection from a subtour solution

Each cut of a subtour solution has a weight of two or more.
Each ordered pair `(u, v)` has weight `x u v * (1 - 1 / n) / 2`.
The `RailBridge.weighted_connection` theorem then gives a connected edge set with a total cost
of `(1 - 1 / n) * objective c x` or less.
-/

namespace FractionalCuts

open Finset

/-- A subtour solution gives a connected edge set with a total cost of
`(1 - 1 / (Fintype.card W : ℝ)) * objective c x` or less. -/
theorem subtour_connection {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    {x : W → W → ℝ} (hx : SubtourFeasible x)
    (c : W → W → ℝ) (hd : ∀ p q, 0 ≤ c p q) :
    ∃ T : Finset (W × W), RailBridge.Connected id T ∧
      (∑ e ∈ T, c e.1 e.2) ≤ (1 - 1 / (Fintype.card W : ℝ)) * objective c x := by
  let s : ℝ := 1 - 1 / (Fintype.card W : ℝ)
  have hn : (1 : ℝ) ≤ Fintype.card W := by
    exact_mod_cast Fintype.card_pos (α := W)
  have hs : 0 ≤ s := sub_nonneg.mpr ((div_le_one (by linarith)).mpr hn)
  let b : W × W → ℝ := fun e => x e.1 e.2 * s / 2
  have hb : ∀ e : W × W, 0 ≤ b e := fun e => by
    have hx0 := hx.nonneg e.1 e.2
    positivity
  have hcut : ∀ g : W → Bool, (∃ i j, g i ≠ g j) →
      (∀ e ∈ (∅ : Finset (W × W)), g (id e).1 = g (id e).2) →
      2 - 2 / (Fintype.card W : ℝ) ≤
        ∑ e : W × W, if g (id e).1 ≠ g (id e).2 then b e else 0 := by
    intro g ⟨i, j, hij⟩ _
    let U : Finset W := univ.filter fun v => g v = true
    have hU : U.Nonempty ∧ U ≠ univ := by
      cases hi : g i <;> cases hj : g j
      · exact (hij (hi.trans hj.symm)).elim
      · refine ⟨⟨j, by simp [U, hj]⟩, fun h => ?_⟩
        have hmem : i ∈ U := h ▸ mem_univ i
        simp [U, hi] at hmem
      · refine ⟨⟨i, by simp [U, hi]⟩, fun h => ?_⟩
        have hmem : j ∈ U := h ▸ mem_univ j
        simp [U, hj] at hmem
      · exact (hij (hi.trans hj.symm)).elim
    have hcutU : 2 ≤ cutWeight x U := hx.subtour U hU.1 hU.2
    have hsum :
        (∑ e : W × W, if g (id e).1 ≠ g (id e).2 then b e else 0) = s * cutWeight x U := by
      rw [← CutObjectives.objective_delta hx.symm U, objective, Fintype.sum_prod_type,
        ← mul_assoc, mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun v _ => ?_
      simp only [id, b, CutObjectives.delta, U, mem_filter, mem_univ, true_and, Bool.decide_eq_true]
      split_ifs <;> ring
    rw [hsum, show 2 - 2 / (Fintype.card W : ℝ) = s * 2 by dsimp only [s]; ring]
    exact mul_le_mul_of_nonneg_left hcutU hs
  obtain ⟨T, hconn, hcost⟩ :=
    RailBridge.weighted_connection (id : W × W → W × W) ∅ b hb hcut
      (fun e => c e.1 e.2) (fun e => hd e.1 e.2)
  refine ⟨T, by simpa using hconn, ?_⟩
  have hobj : (∑ e : W × W, b e * c e.1 e.2) = s * objective c x := by
    rw [objective, Fintype.sum_prod_type, ← mul_assoc, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    dsimp only [b]
    ring
  exact hcost.trans_eq hobj

#print axioms subtour_connection

end FractionalCuts
