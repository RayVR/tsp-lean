import MatchedTours

/-!
# A bound with a fixed choice of routes

On a rail, two different steps delimit an interval.
A connected spanning Eulerian walk crosses its boundary a positive even number of times.
The boundary of a full triangle also has even multiplicity.
Only these necessary conditions enter the bound.
-/

namespace RailBridge.Subdivision

open Finset

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

def RailCuts (R : Equiv.Perm (I × Bool)) (a : I → Fin n → ℕ) : Prop :=
  (∀ i s t, s ≠ t → 2 ≤ a i s + a i t ∧ (a i s + a i t) % 2 = 0) ∧
  ∀ (p : I × Bool) (s : Fin n),
    (a p.1 s + a (R p).1 s + a (R (R p)).1 s) % 2 = 0

variable {R : Equiv.Perm (I × Bool)} {k : ℕ}

omit [Fintype I] in
/-- The three incident counts must all attain their upper bound. -/
theorem cover_of_hits (D : Fin (3 * k) → Finset I)
    (hu : ∀ i, (univ.filter fun j => i ∈ D j).card ≤ k)
    (hl : ∀ j p, 1 ≤ Hits R (D j) p) : Cover R k := by
  have hd (j) : Matching R (D j) := by
    intro p
    have hsum : (∑ t, Hits R (D t) p) ≤ 3 * k := by
      simp only [Hits, sum_add_distrib, ← card_filter]
      have := hu p.1
      have := hu (R p).1
      have := hu (R (R p)).1
      omega
    apply Classical.byContradiction
    intro h
    have he := sum_lt_sum (s := univ) (fun t _ => hl t p)
      ⟨j, mem_univ _, lt_of_le_of_ne (hl j p) (Ne.symm h)⟩
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at he
    omega
  exact ⟨D, hd, cover_exact (Fintype.card_fin _) D hd hu⟩

theorem cover_of_rail_cuts
    (hn : k + 3 ≤ n) (a : Fin (3 * k) → I → Fin n → ℕ)
    (ha : ∀ j, RailCuts R (a j)) (hb : ∀ i t, (∑ j, a j i t) ≤ 4 * k) : Cover R k := by
  let s : Fin n := ⟨0, by omega⟩
  let D := fun j => univ.filter fun i => a j i s % 2 = 0
  have hu (i) : (univ.filter fun j => i ∈ D j).card ≤ k := by
    simp only [D, mem_filter, mem_univ, true_and]
    apply even_rail_bound hn (Fintype.card_fin _) (fun j => a j i) _ _ (hb i)
    · intro j t u
      change a j i t % 2 = a j i u % 2
      by_cases h : t = u
      · rw [h]
      have he := ((ha j).1 i t u h).2
      omega
    · intro j t u ht he
      change a j i t = 0 at ht
      change a j i u = 0 at he
      apply Classical.byContradiction
      intro h
      have hl := ((ha j).1 i t u h).1
      omega
  have hl (j) (p : I × Bool) : 1 ≤ Hits R (D j) p := by
    have he := (ha j).2 p s
    simp only [Hits, D, mem_filter, mem_univ, true_and]
    split_ifs <;> omega
  exact cover_of_hits D hu hl

theorem rail_cuts_of_routes {σ : Equiv.Perm (City I n)} {P : City I n → Steps I n}
    (htri : ∀ p, R (R (R p)) = p) (hc : Spans σ) (hp : ∀ x, Route R x (σ x) (P x)) :
    RailCuts R (count P) := by
  constructor
  · intro i s t hst
    have h := count_parity hp i s t
    have hz := count_zero hp hc i s t
    omega
  · intro p s
    have h := closed_at_vertex htri (closed_route hp (p.1, 0)) s p
    rw [← Nat.cast_add, ← Nat.cast_add] at h
    simpa only [ZMod.val_natCast, ZMod.val_zero] using congrArg ZMod.val h

#print axioms cover_of_rail_cuts
#print axioms rail_cuts_of_routes

end
end RailBridge.Subdivision
