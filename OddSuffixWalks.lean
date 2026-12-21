import ChainSplitLift
import OddChainSuffix

/-!
# Three walks on the example with one external edge on a suffix

The quotient cycles have steps two and one. Three Hamiltonian cycles
on the quotient give a split cover with one triple.
-/

namespace TightChain.OddSuffix
open Finset FractionalCuts RailBridge.Subdivision RailBridge.Subdivision.LineCore

noncomputable section
local instance (i : Fin 5) : DecidableEq (Block i) := LinearOrder.toDecidableEq

private def R : Equiv.Perm (Fin 5 × Bool) where
  toFun p := (p.1 + (if p.2 then 1 else 2),p.2)
  invFun p := (p.1 - (if p.2 then 1 else 2),p.2)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

private def rows (j : Fin 3) (p : Fin 5 × Bool) : ℕ :=
  if p.2 then
    ![![1,0,0,1,0], ![1,0,1,0,0], ![0,1,0,1,0]] j p.1
  else
    ![![1,1,1,0,0], ![0,0,1,1,1], ![1,0,0,1,1]] j p.1

private theorem one_triple : SplitCover R 1 := by
  refine ⟨rows,?_,?_,?_,?_,?_⟩
  · simp only [Nat.even_iff]
    decide +kernel
  · unfold OddQuota
    decide +kernel
  · unfold RailBridge.Connected
    decide +kernel
  · decide +kernel
  · decide +kernel

/-- The four columns below count ab, ad, bc and cd.
The last two columns have the same value. -/
private def internal (j : Fin 3) (i : Fin 5) : ℕ × ℕ × ℕ :=
  let b := rows j (i,true)
  let d := rows j (i + 4,true)
  if b+d = 0 then
    if i = 0 then (2,0,2) else if i = 4 then (0,2,2) else (1,1,1)
  else (d,b,1)

/-- Each row connects each block. Add the contacts to check the degrees
and the suffix totals. Only the second row in the last block crosses
the cut of the upper two cities four times. -/
theorem block_counts :
    (∀ j i,
      let a := rows j (i,false) + rows j (i+3,false)
      let b := rows j (i,true)
      let d := rows j (i+4,true)
      let (u,v,w) := internal j i
      0 < u+v ∧ 0 < w ∧
      (a+u+v)%2 = 0 ∧ (b+u+w)%2 = 0 ∧ (w+w)%2 = 0 ∧ (d+v+w)%2 = 0 ∧
      a+b+d = 2 ∧ u+v+b+d = 2 ∧
      w+v+d = (if j = 1 ∧ i = 4 then 4 else 2)) ∧
    ∀ i, (∑ j, (internal j i).1) ≤ 2 ∧ (∑ j, (internal j i).2.1) ≤ 2 ∧
      (∑ j, (internal j i).2.2) ≤ 4 ∧
      (∑ j, ((internal j i).1 + (internal j i).2.1 + 2*(internal j i).2.2)) =
        ![12,9,10,9,12] i := by
  decide +kernel

private theorem weights (p q : Fin 5 × Bool) :
    2 * portWeight legPort point p q =
      (if R p = q then 1 else 0) + (if R q = p then 1 else 0) := by
  have h : ∀ p q : Fin 5 × Bool,
      (if p.1 = q.1 then 0 else
        ∑ u ∈ univ.filter (fun u : City => legPort u = p),
          ∑ v ∈ univ.filter (fun v : City => legPort v = q), copies u v) =
      (if R p = q then 1 else 0) + (if R q = p then 1 else 0) := by decide +kernel
  have he := congrArg (Nat.cast : ℕ → ℝ) (h p q)
  simp only [Nat.cast_ite,Nat.cast_zero,Nat.cast_add,Nat.cast_one,Nat.cast_sum] at he
  rw [← he]
  simp only [portWeight,point,← sum_div,← Nat.cast_sum]
  split <;> ring

theorem walks : WalkBudget point 1 :=
  walk_budget_of_chain_split (W := Block) feasible
    (fun u v => ⟨copies u v,by unfold point; ring⟩) tight weights one_triple

theorem three_tours (r : City) : EqualTours r point 1 :=
  walks.equalTours (by decide +kernel) r (by decide)

#print axioms block_counts
#print axioms walks
#print axioms three_tours
end
end TightChain.OddSuffix
