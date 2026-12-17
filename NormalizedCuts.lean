import RankOneCuts

/-!
# Half-integral cuts from odd families with even pair distances

For an even family size the ordinary subtour bound suffices.
For an odd size the zero handle adds one unit.
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

theorem of_even (hx : SubtourFeasible x) (hn : 3 ≤ Fintype.card V)
    (hr : ∀ (L : Multiset (Finset V)) (H : V → ℕ),
      (∀ S ∈ L, S.Nonempty ∧ S ≠ univ) → (∀ a b, Even (lengthSum L a b)) →
      Odd L.card → (L.card : ℝ) + 1 ≤ objective (rounded (halfDist L) H) x) :
    Feasible x := by
  apply (rounded_iff hx).mpr
  intro L h b hl
  refine round_of_tree hx hn (by decide) ?_ L h b (fun S hS => (hl S hS).proper)
  intro M hm he
  change ((M.card ⌈/⌉ 2 : ℕ) : ℝ) ≤ objective (treePrice M 2) x
  by_cases ho : Odd M.card
  · have hp : rounded (halfDist M) (fun _ => 0) = fun a b => 2 * treePrice M 2 a b := by
      funext a b
      simp only [rounded,treePrice,Nat.ceilDiv_eq_add_pred_div]
      norm_cast
      omega
    have hh := hr M (fun _ => 0) hm he ho
    rw [hp,objective_mul] at hh
    have hc : 2 * ((M.card ⌈/⌉ 2 : ℕ) : ℝ) = (M.card : ℝ) + 1 := by
      rw [Nat.odd_iff] at ho
      norm_cast
      rw [Nat.ceilDiv_eq_add_pred_div]
      omega
    linarith
  · have hh := tree_floor hx (by decide : 0 < 2) M he
    norm_num at hh
    have hc : 2 * ((M.card ⌈/⌉ 2 : ℕ) : ℝ) = (M.card : ℝ) := by
      rw [Nat.odd_iff] at ho
      norm_cast
      rw [Nat.ceilDiv_eq_add_pred_div]
      omega
    linarith [split_floor hx M hm]

#print axioms of_even
end
end HalfCuts
