import SquareSeries

/-!
# Interfaces of two row cuts

The four intersections of two cuts count each changed square two times.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I]

def boundary (v : I × Bool × Bool → V) (f : V → Bool) : Finset I :=
  univ.filter fun i => view v f i (false,false) ≠ view v f i (true,true)

def quadrant (f g : V → Bool) (q : Bool × Bool) (z : V) : Bool :=
  decide (f z = q.1 ∧ g z = q.2)

theorem boundary_quadrant_subset (v : I × Bool × Bool → V)
    (f g : V → Bool) (q : Bool × Bool) :
    boundary v (quadrant f g q) ⊆ boundary v f ∪ boundary v g := by
  intro i hi
  simp only [boundary,mem_filter,mem_univ,true_and] at hi
  rw [mem_union]
  simp only [boundary,mem_filter,mem_univ,true_and]
  change decide (_ ∧ _) ≠ decide (_ ∧ _) at hi
  by_cases hf : view v f i (false,false) = view v f i (true,true)
  · right
    by_contra hg
    change f (v (i,false,false)) = f (v (i,true,true)) at hf
    change g (v (i,false,false)) = g (v (i,true,true)) at hg
    apply hi
    rw [hf,hg]
  · exact Or.inl hf

private theorem local_count (a b c d : Bool) :
    (∑ q : Bool × Bool,
      if decide (a = q.1 ∧ b = q.2) ≠ decide (c = q.1 ∧ d = q.2) then 1 else 0) =
      2 * (if a ≠ c ∨ b ≠ d then 1 else 0) := by
  revert a b c d
  decide +kernel

theorem boundary_quadrant_sum (v : I × Bool × Bool → V) (f g : V → Bool) :
    (∑ q : Bool × Bool, (boundary v (quadrant f g q)).card) =
      2 * (boundary v f ∪ boundary v g).card := by
  have hc : 2 * (boundary v f ∪ boundary v g).card =
      ∑ i, 2 * (if i ∈ boundary v f ∪ boundary v g then 1 else 0) := by
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite]
    have heq : univ.filter (fun i => i ∈ boundary v f ∪ boundary v g) =
        boundary v f ∪ boundary v g := by
      ext i
      simp
    rw [heq]
    simp [Nat.mul_comm]
  rw [hc]
  simp only [boundary,card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  change (∑ q : Bool × Bool,
      if decide (_ ∧ _) ≠ decide (_ ∧ _) then 1 else 0) = _
  rw [local_count]
  by_cases hf : view v f i (false,false) ≠ view v f i (true,true) <;>
    by_cases hg : view v g i (false,false) ≠ view v g i (true,true) <;>
    simp only [view] at hf hg ⊢ <;>
    simp [hf,hg]

#print axioms boundary_quadrant_sum

end
end SquareAxes
