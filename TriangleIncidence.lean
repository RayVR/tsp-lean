import TriangleRailCost

/-!
# Equality in the rail bound

In each walk, the fraction of even rails is ≥ 1/3.
At the lower ratio, each rail can be even in at most a third of the walks.
Thus each row and column gives equality.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts RailMixture TSPRealTours

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
  {R : Equiv.Perm (I × Bool)} {r : City I n}
  {x : City I n → City I n → ℝ}
  {f : City I n → City I n → ℕ}
  {m : ℕ} {C : ℝ}

private theorem count_equal (D : Fin m → Finset I)
    (hrow : ∀ j, Fintype.card I ≤ 3 * (D j).card)
    (hcol : ∀ i, 3 * (univ.filter fun j => i ∈ D j).card ≤ m) :
    (∀ j, 3 * (D j).card = Fintype.card I) ∧
    (∀ i, 3 * (univ.filter fun j => i ∈ D j).card = m) := by
  have ht : ∑ j, 3 * (D j).card = ∑ i, 3 * (univ.filter fun j => i ∈ D j).card := by
    simp only [card_filter, mul_sum]
    rw [sum_comm]
    simp [← mul_sum, ← sum_filter, ← sum_mul, Nat.mul_comm]
  have hh : ∀ j ∈ univ, Fintype.card I ≤ 3 * (D j).card := fun j _ => hrow j
  have hv : ∀ i ∈ univ, 3 * (univ.filter fun j => i ∈ D j).card ≤ m :=
    fun i _ => hcol i
  have hsum : ∑ _ : Fin m, Fintype.card I = ∑ _ : I, m := by simp [Nat.mul_comm]
  have hu := sum_le_sum hv
  have hl := sum_le_sum hh
  rw [← ht, ← hsum] at hu
  have he := le_antisymm hl hu
  refine ⟨fun j => ((sum_eq_sum_iff_of_le hh).mp he j (mem_univ _)).symm, ?_⟩
  rw [ht, hsum] at he
  exact fun i => (sum_eq_sum_iff_of_le hv).mp he.symm i (mem_univ _)

private theorem price_count (F : Fin m → City I n → City I n → ℕ)
    (hl : ∀ j i, LocalRailBound R (F j) i) (i : I) :
    let d := (univ.filter fun j => i ∈ evenRails R (F j)).card
    m * (n + 2) + d * n ≤ ∑ j, railPrice R (F j) i ∧
    (m * (n + 2) + d * n = ∑ j, railPrice R (F j) i →
      ∀ j, railPrice R (F j) i =
        n + 2 + if i ∈ evenRails R (F j) then n else 0) := by
  let b (j : Fin m) := n + 2 + if i ∈ evenRails R (F j) then n else 0
  have he : ∑ j, b j =
      m * (n + 2) + (univ.filter fun j => i ∈ evenRails R (F j)).card * n := by
    simp only [b, sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, card_univ,
      Fintype.card_fin, Nat.mul_add]
  have h : ∀ j ∈ univ, b j ≤ railPrice R (F j) i :=
    fun j _ => (railPrice_lower (hl j) i).1
  dsimp only
  rw [← he]
  exact ⟨sum_le_sum h, fun e j => ((sum_eq_sum_iff_of_le h).mp e j (mem_univ _)).symm⟩

/-- Each matching is balanced. Each even rail has a zero entry. -/
theorem triangle_equality (hn : 0 < n) (hsize : 3 ≤ Fintype.card (City I n))
    (hR : ∀ p, p.1 ≠ (R p).1) (hsep : ∀ p, R (R p) ≠ p)
    (htri : ∀ p, R (R (R p)) = p)
    (hv : Value r R x) (hx : SubtourFeasible x)
    (hC : 0 ≤ C) (hlim : 3 * C * (n + 2) ≤ m * (4 * n + 6))
    (F : Fin m → City I n → City I n → ℕ)
    (hload : ∀ u v, ((∑ j, F j u v : ℕ) : ℝ) ≤ C * x u v)
    (hl : ∀ j i, LocalRailBound R (F j) i) :
    (∀ j, Matching R (evenRails R (F j))) ∧
    (∀ i, 3 * (univ.filter fun j => i ∈ evenRails R (F j)).card = m) ∧
    (∀ j i, railPrice R (F j) i =
      n + 2 + if i ∈ evenRails R (F j) then n else 0) ∧
    (∃ a : ℕ, C = 2 * a) ∧ 3 * C * (n + 2) = m * (4 * n + 6) := by
  let D := fun j => evenRails R (F j)
  let d := fun i => (univ.filter fun j => i ∈ D j).card
  let B (i : I) := m * (n + 2) + d i * n
  let P (i : I) := ∑ j, railPrice R (F j) i
  have hu := railPrice_upper hn hsize hR hsep hv hx hC F hload
  have hlower (i : I) : (B i : ℝ) ≤ P i := by
    exact_mod_cast (price_count F hl i).1
  have hcol (i : I) : 3 * d i ≤ m := by
    have h : (B i : ℝ) ≤ C * (n + 2) := (hlower i).trans (hu i).1
    dsimp only [B] at h
    push_cast at h
    have ht : (3 * (d i : ℝ)) * n ≤ m * (n : ℝ) := by linarith
    apply Nat.le_of_mul_le_mul_right _ hn
    exact_mod_cast ht
  have he := count_equal D (fun j => (matching_criterion (evenRails_hit hR htri (hl j))).1) hcol
  have hh (i : I) : B i = P i ∧ (P i : ℝ) = C * (n + 2) ∧
      3 * C * (n + 2) = m * (4 * n + 6) := by
    have h : (3 : ℝ) * (d i : ℝ) = m := by exact_mod_cast he.2 i
    have hb : 3 * (B i : ℝ) = m * (4 * (n : ℝ) + 6) := by
      dsimp only [B]
      push_cast
      rw [← h]
      ring
    have hl' := hlower i
    have hu' : (P i : ℝ) ≤ C * (n + 2) := (hu i).1
    have hh : (B i : ℝ) = P i := by linarith
    exact ⟨by exact_mod_cast hh, by linarith, by linarith⟩
  exact ⟨fun j => (matching_criterion (evenRails_hit hR htri (hl j))).2 (he.1 j).le, he.2,
    fun j i => (price_count F hl i).2 (hh i).1 j, (hu r.1).2 (hh r.1).2.1,
    (hh r.1).2.2⟩

#print axioms triangle_equality

/-- The integral cap load gives a divisibility condition on the walk count. -/
theorem triangle_count_dvd {k a : ℕ}
    (h : 3 * (2 * (a : ℝ)) * (n + 2) = ↑(3 * k : ℕ) * (4 * (n : ℝ) + 6)) :
    n + 2 ∣ k := by
  have hr : (a : ℝ) * (n + 2) + k = 2 * (k : ℝ) * (n + 2) := by
    push_cast at h
    linarith
  have he : a * (n + 2) + k = 2 * k * (n + 2) := by exact_mod_cast hr
  exact (Nat.dvd_add_iff_right (dvd_mul_left (n + 2) a)).mpr
    (by rw [he]; exact dvd_mul_left (n + 2) (2 * k))

#print axioms triangle_count_dvd

end

end RailBridge.Subdivision
