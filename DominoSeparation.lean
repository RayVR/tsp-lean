import DominoReduction

/-!
# Domino parity with arbitrary intersections

A triple can have three different labels in each of two partitions.
Three subtour inequalities then replace these two partitions.
-/

namespace Domino
open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

/-- The test needs only families in which no triple has three labels in two partitions. -/
theorem of_separate (hx : SubtourFeasible x)
    (hb : ∀ {J : Type} (s : Finset J) (P : J → V → Fin 3) (H : V → ℕ),
      (∀ i ∈ s, Function.Surjective (P i)) → Odd s.card → Separate s P →
        3 * (s.card : ℝ) + 1 ≤ objective (price s P H) x) :
    Feasible x := by
  classical
  refine ⟨hx,?_⟩
  intro J s P H hs ho
  induction s using Finset.strongInductionOn generalizing H
  · rename_i s ih
    by_cases hd : Separate s P
    · exact hb s P H hs ho hd
    unfold Separate at hd
    push_neg at hd
    obtain ⟨i,hi,j,hj,hne,u,v,w,ha,hb'⟩ := hd
    let t := (s.erase i).erase j
    have hj' := mem_erase.mpr ⟨hne.symm,hj⟩
    have ht : t ⊂ s := (erase_ssubset hj').trans (erase_ssubset hi)
    have hsize : t.card + 2 = s.card := by
      unfold t
      rw [card_erase_of_mem hj',card_erase_of_mem hi]
      have hcard := card_pos.mpr (show (s.erase i).Nonempty from ⟨_,hj'⟩)
      rw [card_erase_of_mem hi] at hcard
      omega
    have hc (a b : V) : count s P a b = step (P i) a b + step (P j) a b + count t P a b := by
      unfold count t
      rw [← add_sum_erase _ _ hi,← add_sum_erase _ _ hj',add_assoc]
    obtain ⟨K,hK⟩ := remove_pair hx s P H i j t hc ha hb'
    have hot : Odd t.card := by rw [Nat.odd_iff] at ho ⊢; omega
    have hprev := ih t ht K (fun l hl => hs l (ht.1 hl)) hot
    have he : (t.card : ℝ) + 2 = s.card := by exact_mod_cast hsize
    linarith

#print axioms of_separate
end
end Domino
