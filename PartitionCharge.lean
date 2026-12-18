import PartitionDensity
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Card

/-!
# A partition bound from vertex charges

The proof counts each edge across blocks two times and uses each vertex charge one time.
-/

namespace RailBridge

open Finset

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]

/-- Sum the lower bounds on the cuts of the blocks. -/
theorem partition_edges (ends : E → I × I) (g : I → I) (k : ℕ) (a : I → ℕ)
    (hcut : ∀ j ∈ univ.image g, (∃ i, g i ≠ j) →
      k ≤ (univ.filter fun e =>
        decide (g (ends e).1 = j) ≠ decide (g (ends e).2 = j)).card +
        ∑ i ∈ univ.filter (fun i => g i = j), a i)
    (hm : 1 < (univ.image g).card) :
    k * (univ.image g).card ≤ 2 * (univ.filter fun e =>
      g (ends e).1 ≠ g (ends e).2).card + ∑ i, a i := by
  let B := univ.image g
  let X := univ.filter fun e => g (ends e).1 ≠ g (ends e).2
  let r := fun j e => decide (g (ends e).1 = j) ≠ decide (g (ends e).2 = j)
  change 1 < B.card at hm
  have hother (j : I) : ∃ i, g i ≠ j := by
    obtain ⟨z, hz, hzj⟩ := exists_ne_of_one_lt_card (s := B) (by omega) j
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    exact ⟨i, hzj⟩
  have hedge (e : E) :
      (B.bipartiteBelow r e).card = if g (ends e).1 ≠ g (ends e).2 then 2 else 0 := by
    let u := g (ends e).1
    let v := g (ends e).2
    have hu : u ∈ B := mem_image_of_mem _ (mem_univ _)
    have hv : v ∈ B := mem_image_of_mem _ (mem_univ _)
    by_cases huv : u = v
    · have heq : g (ends e).1 = g (ends e).2 := huv
      simp [bipartiteBelow, r, heq]
    have heq : B.bipartiteBelow r e = {u, v} := by
      ext j
      change j ∈ B.filter (fun j => decide (u = j) ≠ decide (v = j)) ↔ _
      by_cases hj : u = j
      · subst j
        simp [hu, Ne.symm huv]
      by_cases hj' : v = j
      · subst j
        simp [hv, huv]
      simp [hj, hj', Ne.symm hj, Ne.symm hj']
    rw [heq, card_pair huv, if_pos huv]
  have hcross : (∑ j ∈ B, (univ.bipartiteAbove r j).card) = 2 * X.card := by
    rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow,
      sum_congr rfl (fun e _ => hedge e), ← sum_filter]
    change (∑ _e ∈ X, 2) = 2 * X.card
    simp [mul_comm]
  have hsum : k * B.card ≤ 2 * X.card + ∑ i, a i := by
    calc
      k * B.card = ∑ _j ∈ B, k := by simp [mul_comm]
      _ ≤ ∑ j ∈ B,
          ((univ.bipartiteAbove r j).card + ∑ i ∈ univ.filter (fun i => g i = j), a i) :=
        sum_le_sum fun j hj => hcut j hj (hother j)
      _ = 2 * X.card + ∑ i, a i := by
        rw [sum_add_distrib, hcross,
          sum_fiberwise_of_maps_to (g := g) (t := B) (fun i hi => mem_image_of_mem g hi)]
  exact hsum

/-- A total charge of at most `k` gives a bound on the partition ratio. -/
theorem partition_charge (ends : E → I × I) (g : I → I) (k : ℕ) (a : I → ℕ)
    (hbudget : ∑ i, a i ≤ k)
    (hcut : ∀ j ∈ univ.image g, (∃ i, g i ≠ j) →
      k ≤ (univ.filter fun e =>
        decide (g (ends e).1 = j) ≠ decide (g (ends e).2 = j)).card +
        ∑ i ∈ univ.filter (fun i => g i = j), a i) :
    (k : ℝ) * density ends g ≤ 2 := by
  let B := univ.image g
  let X := univ.filter fun e => g (ends e).1 ≠ g (ends e).2
  by_cases hm : B.card ≤ 1
  · have hz : B.card - 1 = 0 := Nat.sub_eq_zero_of_le hm
    simp [density, B, X, hz]
  have hsum : k * B.card ≤ 2 * X.card + k :=
    (partition_edges ends g k a hcut (lt_of_not_ge hm)).trans (Nat.add_le_add_left hbudget _)
  have hcard : B.card = (B.card - 1) + 1 := by omega
  rw [hcard, Nat.mul_add] at hsum
  have hnat : k * (B.card - 1) ≤ 2 * X.card := by omega
  by_cases hzero : X.card = 0
  · simp [density, X, hzero]
  have hxpos : (0 : ℝ) < X.card := by exact_mod_cast Nat.pos_of_ne_zero hzero
  rw [density, ← mul_div_assoc]
  exact (div_le_iff₀ hxpos).2 (by exact_mod_cast hnat)

#print axioms partition_edges
#print axioms partition_charge

end RailBridge
