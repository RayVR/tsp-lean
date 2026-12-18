import RouteCounts
import LongRail

/-!
# The budget for even rails

At each vertex one or more rails have even multiplicity.
A second even rail increases the lower bound on the total length.
-/

namespace RailBridge.Subdivision

open Finset

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

def evens (P : City I n → Steps I n) (a : Fin n) : Finset I :=
  univ.filter fun i => count P i a % 2 = 0

private theorem three_odd (i j k : ℕ) (h : (i : ZMod 2) + j + k = 0) :
    i % 2 = 0 ∨ j % 2 = 0 ∨ k % 2 = 0 := by
  rw [← Nat.cast_add, ← Nat.cast_add] at h
  have he := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_zero] at he
  omega

variable {R : Equiv.Perm (I × Bool)} {σ : Equiv.Perm (City I n)}
    {P : City I n → Steps I n} (hp : ∀ x, Route R x (σ x) (P x)) (hc : Spans σ)
    (htri : ∀ p, R (R (R p)) = p)

include hp htri in
theorem hits_positive (a : Fin n) (p : I × Bool) : 1 ≤ Hits R (evens P a) p := by
  have h := closed_at_vertex htri (closed_route hp (p.1, 0)) a p
  have he := three_odd _ _ _ h
  simp only [Hits, evens, mem_filter, mem_univ, true_and]
  rcases he with h | h | h <;> rw [if_pos h] <;> omega

theorem hits_sum (R : Equiv.Perm (I × Bool)) (D : Finset I) :
    (∑ p, Hits R D p) = 6 * D.card := by
  let f := fun p : I × Bool => if p.1 ∈ D then 1 else 0
  have hs : (∑ p, f p) = 2 * D.card := by
    rw [Fintype.sum_prod_type]
    simp only [f, Fintype.sum_bool, sum_add_distrib, two_mul]
    rw [← card_filter]
    simp
  unfold Hits
  change (∑ p, (f p + f (R p) + f (R (R p)))) = _
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp R (fun p => f (R p)), Equiv.sum_comp R f, hs]
  omega

theorem matching_criterion {D : Finset I} (h : ∀ p, 1 ≤ Hits R D p) :
    Fintype.card I ≤ 3 * D.card ∧ (3 * D.card ≤ Fintype.card I → Matching R D) := by
  have hs := sum_le_sum (s := univ) fun p _ => h p
  rw [sum_const, smul_eq_mul, mul_one, card_univ, Fintype.card_prod, Fintype.card_bool, hits_sum] at hs
  refine ⟨by omega, ?_⟩
  intro he p
  by_contra hn
  have hu := sum_lt_sum (s := univ) (fun q _ => h q) ⟨p, mem_univ _, lt_of_le_of_ne (h p) (Ne.symm hn)⟩
  rw [sum_const, smul_eq_mul, mul_one, card_univ, Fintype.card_prod, Fintype.card_bool, hits_sum] at hu
  omega

def minimum (n : ℕ) (D : Finset I) (i : I) : ℕ := n + if i ∈ D then n - 2 else 0

include hp hc in
theorem load_bound (hn : 2 ≤ n) (a : Fin n) (i : I) :
    minimum n (evens P a) i ≤ load P i := by
  have he := rail_minimum (count P i) (count_parity hp i) (count_zero hp hc i) a
  simp only [minimum, load, evens, mem_filter, mem_univ, true_and]
  split_ifs at * <;> omega

theorem sum_minimum (n : ℕ) (D : Finset I) :
    (∑ i, minimum n D i) = Fintype.card I * n + D.card * (n - 2) := by
  simp only [minimum, sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, card_univ]
  simp

include hp hc in
theorem total_bound (hn : 2 ≤ n) (a : Fin n) :
    Fintype.card I * n + (evens P a).card * (n - 2) ≤ total P := by
  rw [← sum_minimum]
  exact sum_le_sum fun i _ => load_bound hp hc hn a i

include hp hc htri in
theorem base_bound (hn : 2 ≤ n) :
    4 * Fintype.card I * n ≤ 3 * total P + 2 * Fintype.card I := by
  let a : Fin n := ⟨0, by omega⟩
  have h := (matching_criterion (hits_positive hp htri a)).1
  have he := total_bound hp hc hn a
  have h1 := Nat.mul_le_mul_right (n - 2) h
  have h2 : Fintype.card I * n = Fintype.card I * (n - 2) + 2 * Fintype.card I := by
    rw [mul_comm 2, ← Nat.mul_add, Nat.sub_add_cancel hn]
  nlinarith only [he, h1, h2]

include hp hc htri in
theorem cheap_matching (hn : 4 ≤ n) (a : Fin n)
    (h : 12 * total P + 8 * Fintype.card I < 16 * Fintype.card I * n + 3 * (n - 2)) :
    Matching R (evens P a) := by
  apply (matching_criterion (hits_positive hp htri a)).2
  by_contra! hg
  have he := total_bound hp hc (by omega) a
  have h1 := Nat.mul_le_mul_right (n - 2) hg
  have h2 : Fintype.card I * n = Fintype.card I * (n - 2) + 2 * Fintype.card I := by
    rw [mul_comm 2, ← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  nlinarith only [he, h1, h2, h, show 0 ≤ n - 2 by omega]

#print axioms cheap_matching

end
end RailBridge.Subdivision
