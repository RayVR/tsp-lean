import ReducedTrees

namespace HalfCuts

open Finset FractionalCuts CutObjectives

private theorem inside_le_card_sub_one {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (S : Finset V) (hS : S.Nonempty) (hproper : S ≠ univ) :
    objective (fun a b => (inside S a b : ℝ)) x ≤ S.card - 1 := by
  have hid := objective_inside_add_slack hx S
  have hcut := hx.subtour S hS hproper
  unfold slack at hid
  linarith

/-- A shift by one internal-edge price preserves the rounded tree inequality. -/
theorem shift_price {V : Type} [Fintype V] [DecidableEq V]
    {x : V → V → ℝ} (hx : SubtourFeasible x) {k : ℕ} (hk : 0 < k)
    (S : Finset V) (hS : S.Nonempty) (hproper : S ≠ univ)
    (M N : Multiset (Finset V))
    (hcard : N.card = M.card + k * (S.card - 1))
    (hlength : ∀ a b, a ≠ b →
      lengthSum N a b = lengthSum M a b + 2 * k * inside S a b)
    (heM : ∀ a b, Even (lengthSum M a b)) :
    (∀ a b, Even (lengthSum N a b)) ∧
      (((N.card ⌈/⌉ k : ℕ) : ℝ) ≤ objective (treePrice N k) x →
        ((M.card ⌈/⌉ k : ℕ) : ℝ) ≤ objective (treePrice M k) x) := by
  have heN : ∀ a b, Even (lengthSum N a b) := by
    intro a b
    by_cases hab : a = b
    · subst b
      simp [lengthSum, across]
    · rw [hlength a b hab]
      exact (heM a b).add (by exact ⟨k * inside S a b, by ring⟩)
  refine ⟨heN, ?_⟩
  intro hN
  have hhalf (a b : V) (hab : a ≠ b) :
      halfDist N a b = halfDist M a b + k * inside S a b := by
    unfold halfDist
    rw [hlength a b hab]
    obtain ⟨d, hd⟩ := heM a b
    rw [hd]
    rw [show 2 * k * inside S a b = 2 * (k * inside S a b) by ring]
    rw [Nat.add_mul_div_left]
    omega
  have hprice (a b : V) (hab : a ≠ b) :
      treePrice N k a b = treePrice M k a b + inside S a b := by
    unfold treePrice
    rw [hhalf a b hab, ceilDiv_add_mul]
    · norm_cast
    · exact hk
  have hobjective : objective (treePrice N k) x =
      objective (treePrice M k) x + objective (fun a b => (inside S a b : ℝ)) x := by
    unfold objective
    rw [← mul_add]
    congr 1
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hab : a = b
    · subst b
      simp [hx.diag_zero]
    · rw [hprice a b hab]
      ring
  have hceil : N.card ⌈/⌉ k = M.card ⌈/⌉ k + (S.card - 1) := by
    rw [hcard, ceilDiv_add_mul M.card (S.card - 1) k hk]
  have hinside := inside_le_card_sub_one hx S hS hproper
  rw [hceil, hobjective] at hN
  push_cast at hN
  rw [Nat.cast_sub (card_pos.mpr hS)] at hN
  norm_num at hN hinside
  linarith

#print axioms shift_price

end HalfCuts
