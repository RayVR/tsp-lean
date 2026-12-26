import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Int.LeastGreatest

/-!
# Integral dual prices for a finite assignment

Maximize the difference between row and column prices. If the tight
entries fail Hall's condition, increase the prices on the deficient rows
and their tight neighbors by one. Integrality preserves feasibility.
-/

namespace RailBridge.Layers
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem price_raise (p : V → ℤ) (S : Finset V) :
    ∑ i, (p i + if i ∈ S then (1 : ℤ) else 0) = (∑ i, p i) + S.card := by
  rw [sum_add_distrib,← sum_filter]
  simp

/-- There are integer prices with a tight permutation for each
nonnegative integer table. No metric hypothesis is necessary. -/
theorem integral_assignment (c : V → V → ℕ) :
    ∃ (p q : V → ℤ) (σ : Equiv.Perm V), (∀ i j, p i ≤ (c i j : ℤ) + q j) ∧
      ∀ i, p i = (c i (σ i) : ℤ) + q (σ i) := by
  let A (z : ℤ) := ∃ p q : V → ℤ, (∀ i j, p i ≤ (c i j : ℤ) + q j) ∧
    z = (∑ i, p i) - ∑ j, q j
  have hzero : ∃ z, A z := ⟨0,0,0,by simp,by simp⟩
  have hb : ∃ b, ∀ z, A z → z ≤ b := by
    refine ⟨∑ i, (c i i : ℤ),?_⟩
    rintro _ ⟨p,q,h,rfl⟩
    rw [sub_le_iff_le_add,← sum_add_distrib]
    exact sum_le_sum fun i _ => h i i
  obtain ⟨z,⟨p,q,h,hz⟩,hmax⟩ := Int.exists_greatest_of_bdd hb hzero
  let N (i : V) := univ.filter fun j => p i = (c i j : ℤ) + q j
  have hall (S : Finset V) : S.card ≤ (S.biUnion N).card := by
    let T := S.biUnion N
    let p' (i) := p i + if i ∈ S then (1 : ℤ) else 0
    let q' (j) := q j + if j ∈ T then (1 : ℤ) else 0
    have h' (i j) : p' i ≤ (c i j : ℤ) + q' j := by
      have hh := h i j
      have hj (hi : i ∈ S) (he : p i = (c i j : ℤ) + q j) : j ∈ T :=
        mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,he⟩⟩
      unfold p' q'
      split_ifs with hi ht
      · omega
      · have := mt (hj hi) ht
        omega
      · omega
      · omega
    have hh := hmax _ ⟨p',q',h',rfl⟩
    unfold p' q' at hh
    rw [price_raise,price_raise,hz] at hh
    change S.card ≤ T.card
    omega
  obtain ⟨f,hf,hN⟩ := (all_card_le_biUnion_card_iff_exists_injective N).mp hall
  exact ⟨p,q,Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf,rfl⟩),h,fun i => (mem_filter.mp (hN i)).2⟩

#print axioms integral_assignment

end RailBridge.Layers
