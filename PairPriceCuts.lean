import SpanningPairs
import ConnectedFlowPair

/-!
# The actual price of the connections between groups

Charge a minimum completion of the split pairs. The completion on the
graph of groups can change from one row to the next.
-/

namespace RailBridge.Pairs

open Finset Module
open scoped Classical
noncomputable section

local notation "𝔽" => ZMod 2
variable {I J B : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {R : Equiv.Perm (I × Bool)} {u v : J → I × Bool} {site : I → B}
open Chords
variable {U : I → I × Bool → 𝔽} {F : Finset (I × Bool)} {w : I × Bool → ℝ}
open scoped symmDiff
variable [DecidableEq J] {g : J → B × B} {S A : Finset J}

/-- Charge only a minimum connection between components of the split pairs. -/
theorem pair_completion (hr : Single R) (hU : Columns R U) (hw : ∀ p, 0 ≤ w p)
    (ha : Connected g univ)
    (hc : ∀ T : Finset J, Connected g T →
      Connects R (fun j : ↥T => u j.val) (fun j : ↥T => v j.val) F)
    {x : I × Bool → 𝔽} (hx : balanced R x) (hs : ∀ j, j ∈ S ↔ x (u j) + x (v j) = 1) :
    cheaper R U w (changes R x) ≤ (∑ p, w p) / 2 + (∑ p ∈ F, w p) +
      fee g (fun j => min (w (u j)) (w (v j))) S := by
  let m (j) := min (w (u j)) (w (v j))
  obtain ⟨C,hC,ht⟩ := fee_attained (w := m) (X := S) ha
  apply (cheaper_pair_bound hr hU hw (hc _ hC) hx).trans
  apply add_le_add le_rfl
  rw [ht]
  let a (j : J) := if x (u j) + x (v j) = 0 then m j else 0
  change (∑ j : ↥(S ∪ C), a j.val) ≤ _
  calc
    _ = ∑ j ∈ S ∪ C, a j := sum_coe_sort _ a
    _ ≤ ∑ j ∈ S ∪ C, if j ∈ C then m j else 0 := by
      refine sum_le_sum fun j hj => ?_
      have hm : 0 ≤ m j := le_min (hw _) (hw _)
      by_cases hj' : j ∈ C
      · simp only [a,if_pos hj']
        split <;> first | exact le_rfl | exact hm
      have he := (hs j).mp ((mem_union.mp hj).resolve_right hj')
      simp [a,he,hj']
    _ = _ := by rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr subset_union_right]

/-- Two good subsets and their sum give the required occurrence counts.
Each pays for its own connection. -/
theorem three_completions (hr : Single R) (hU : Columns R U) (hw : ∀ p, 0 ≤ w p)
    (ha : Connected g univ)
    (hc : ∀ T : Finset J, Connected g T →
      Connects R (fun j : ↥T => u j.val) (fun j : ↥T => v j.val) F)
    {x y : I × Bool → 𝔽} (hx : balanced R x) (hy : balanced R y)
    (he : ∀ i, change R x (i,false) = 1 ∨ change R y (i,false) = 1)
    (hs : ∀ j, j ∈ S ↔ x (u j) + x (v j) = 1)
    (hy' : ∀ j, j ∈ A ↔ y (u j) + y (v j) = 1)
    (hb : let m (j) := min (w (u j)) (w (v j))
          6 * (∑ p ∈ F, w p) + 2 * (fee g m A + fee g m S + fee g m (S ∆ A)) ≤ ∑ p, w p) :
    ∃ D : Fin 3 → Finset I, (∀ i, (univ.filter fun k => i ∈ D k).card = 2) ∧
      (∑ k, cheaper R U w (D k)) ≤ 2 * ∑ p, w p := by
  have hz : balanced R (x+y) := by
    rw [balanced_iff,map_add,balanced_iff.mp hx,balanced_iff.mp hy,add_zero]
  have ht (j) : j ∈ S ∆ A ↔ (x+y) (u j) + (x+y) (v j) = 1 := by
    rw [mem_symmDiff,hs,hy',Pi.add_apply,Pi.add_apply,add_add_add_comm]
    exact (show ∀ a b : 𝔽, (a = 1 ∧ ¬ b = 1 ∨ b = 1 ∧ ¬ a = 1) ↔ a + b = 1 by decide) _ _
  let z := ![x,y,x+y]
  refine ⟨fun k => changes R (z k),fun i => ?_,?_⟩
  · simp only [changes,mem_filter,mem_univ,true_and,card_filter,Fin.sum_univ_three]
    exact three_bits _ _ _ (change_add x y _) (he i)
  rw [Fin.sum_univ_three]
  change cheaper R U w (changes R x) + cheaper R U w (changes R y) +
    cheaper R U w (changes R (x+y)) ≤ _
  have h₁ := pair_completion hr hU hw ha hc hx hs
  have h₂ := pair_completion hr hU hw ha hc hy hy'
  have h₃ := pair_completion hr hU hw ha hc hz ht
  dsimp only at hb
  linarith only [h₁,h₂,h₃,hb]

#print axioms pair_completion
#print axioms three_completions

end
end RailBridge.Pairs
