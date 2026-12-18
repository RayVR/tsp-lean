import ShortRoute

/-!
# A single matching for all price tests on a tour

Give one rail price five and the others price four. The lower bound uses the
same matching for each choice of the more expensive rail.
-/

namespace RailBridge.Subdivision

open Finset

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

open TSPRealTours

def tilt (i j : I) : ℝ := 4 + if j = i then 1 else 0

theorem tilt_total (i : I) (n : ℕ) :
    (∑ j, (n : ℝ) * tilt i j) = 4 * Fintype.card I * n + n := by
  simp [tilt, mul_add, sum_add_distrib, mul_ite]
  ring

theorem tilt_price (i : I) (P : City I n → Steps I n) :
    (∑ x, price (tilt i) (P x)) = ((4 * total P + load P i : ℕ) : ℝ) := by
  rw [sum_price]
  simp [tilt, add_mul, sum_add_distrib, ite_mul, total, mul_sum]

variable {R : Equiv.Perm (I × Bool)} {σ : Equiv.Perm (City I n)}
    (hR : ∀ p, p.1 ≠ (R p).1) (htri : ∀ p, R (R (R p)) = p)
    (hs : Simple R) (hm : ∃ D, Matching R D)
    (hn : 8 * Fintype.card I + 4 ≤ n)

omit [DecidableEq I] in
private theorem tilt_count (P : City I n → Steps I n) (i : I) :
    (∑ x, (4 * lengthOf (P x) + uses (P x) i)) = 4 * total P + load P i := by
  rw [sum_add_distrib, ← mul_sum, ← load_sum]
  unfold lengthOf total
  rw [sum_comm]
  simp only [load_sum]

include hR htri hs hm hn in
theorem order_matching (hc : Spans σ) :
    ∃ D, Matching R D ∧ ∀ (i : I) (Q : City I n → Steps I n), (∀ x, Route R x (σ x) (Q x)) →
      16 * Fintype.card I * n + 3 * minimum n D i ≤
        3 * (4 * total Q + load Q i) + 8 * Fintype.card I := by
  let a : Fin n := ⟨0, by omega⟩
  by_cases h : ∃ P : City I n → Steps I n, (∀ x, Route R x (σ x) (P x)) ∧
      12 * total P + 8 * Fintype.card I < 16 * Fintype.card I * n + 3 * (n - 2)
  · obtain ⟨P, hp, hb⟩ := h
    refine ⟨evens P a, cheap_matching hp hc htri (by omega) a hb, ?_⟩
    intro i Q hq
    have h1 := sum_le_sum (s := univ) fun x _ =>
      route_stability hs hR htri (hp x) (hq x) (short_route hp hc hR htri hn hb x) i
    rw [tilt_count, tilt_count] at h1
    have h2 := base_bound hp hc htri (by omega)
    have h3 := load_bound hp hc (by omega) a i
    nlinarith only [h1, h2, h3]
  · obtain ⟨D, hd⟩ := hm
    refine ⟨D, hd, ?_⟩
    intro i Q hq
    have h1 := not_lt.mp (fun hh => h ⟨Q, hq, hh⟩)
    have h2 := load_bound hq hc (by omega) a i
    unfold minimum at h2 ⊢
    split <;> omega

include hR htri hs hm hn in
theorem tour_matching {r : City I n} {l : List (City I n)} (ht : IsTour r l) :
    ∃ D, Matching R D ∧ ∀ (i : I) (P : City I n → City I n → Steps I n) (c : City I n → City I n → ℝ),
      (∀ x y, Route R x y (P x y)) → (∀ x y, c x y = price (tilt i) (P x y)) →
      16 * (Fintype.card I : ℝ) * n + 3 * n +
        3 * ((n : ℝ) - 2) * (if i ∈ D then 1 else 0) ≤
        3 * pathCost c r l r + 8 * Fintype.card I := by
  obtain ⟨σ, hc, he⟩ := tour_order ht
  obtain ⟨D, hd, hb⟩ := order_matching hR htri hs hm hn hc
  refine ⟨D, hd, ?_⟩
  intro i P c hp hw
  let Q := fun x => P x (σ x)
  have h := hb i Q (fun x => hp x (σ x))
  have heq : pathCost c r l r = ((4 * total Q + load Q i : ℕ) : ℝ) := by
    rw [he]
    simp only [hw]
    exact tilt_price i Q
  rw [heq]
  have h' := Nat.cast_le (α := ℝ) |>.mpr h
  unfold minimum at h'
  split_ifs at h' ⊢ <;> push_cast [Nat.cast_sub (show 2 ≤ n by omega)] at h' ⊢ <;> linarith only [h']

#print axioms tour_matching

end
end RailBridge.Subdivision
