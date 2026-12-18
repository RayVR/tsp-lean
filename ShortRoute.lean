import RailBudget
import RouteSeparation

/-!
# A short route in a tour of low total cost

Each odd rail contributes at most one step to a route plus its excess.
Each path uses steps from at most one even rail.
A price increase of one quarter on one rail preserves the minimum.
-/

namespace RailBridge.Subdivision

open Finset

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

variable {R : Equiv.Perm (I × Bool)} {σ : Equiv.Perm (City I n)}
    {P : City I n → Steps I n} (hp : ∀ x, Route R x (σ x) (P x)) (hc : Spans σ)
    (hR : ∀ p, p.1 ≠ (R p).1) (htri : ∀ p, R (R (R p)) = p)

omit [Fintype I] in
private theorem step_choice (Q : Steps I n) (a : Fin n) (D : Finset I)
    (h : ∀ i, i ∉ D → uses Q i < n) :
    ∃ s : I → Fin n, (∀ i, i ∉ D → Q i (s i) = 0) ∧
      ∀ i ∈ D, Q i (s i) = 0 → uses Q i = 0 := by
  have he (i : I) : ∃ t, (i ∉ D → Q i t = 0) ∧ (i ∈ D → Q i t = 0 → uses Q i = 0) := by
    by_cases hi : i ∈ D
    · by_cases hu : ∃ t, Q i t ≠ 0
      · obtain ⟨t, ht⟩ := hu
        exact ⟨t, by simp [hi, ht]⟩
      · push_neg at hu
        exact ⟨a, by simp [hi, uses, hu]⟩
    have hz : ∃ t, Q i t = 0 := by
      by_contra! hn
      have he := sum_le_sum (s := univ) fun t _ =>
        show 1 ≤ (Q i t).val from Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero (Q i t)).mp (hn t))
      exact not_le.mpr (h i hi) (by simpa [uses] using he)
    obtain ⟨t, ht⟩ := hz
    exact ⟨t, by simp [hi, ht]⟩
  choose s hs hu using he
  exact ⟨s, hs, hu⟩

include hp hc hR htri in
theorem short_route (hn : 8 * Fintype.card I + 4 ≤ n)
    (h : 12 * total P + 8 * Fintype.card I < 16 * Fintype.card I * n + 3 * (n - 2))
    (x : City I n) : 8 * lengthOf (P x) < 11 * n := by
  let a : Fin n := ⟨0, by omega⟩
  let D := evens P a
  have hd : Matching R D := cheap_matching hp hc htri (by omega) a h
  let e := fun i => load P i - minimum n D i
  have he (i) : e i + minimum n D i = load P i :=
    Nat.sub_add_cancel (load_bound hp hc (by omega) a i)
  have hslack : 4 * (∑ i, e i) < n - 2 := by
    have hsum : (∑ i, e i) + (∑ i, minimum n D i) = total P := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => he i
    rw [sum_minimum] at hsum
    have hd' : Fintype.card I ≤ 3 * D.card := (matching_criterion (hits_positive hp htri a)).1
    have h1 := Nat.mul_le_mul_right (n - 2) hd'
    have h2 : Fintype.card I * n = Fintype.card I * (n - 2) + 2 * Fintype.card I := by
      rw [mul_comm 2, ← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    nlinarith only [h, hsum, h1, h2]
  have hu (i : I) (hi : i ∉ D) : uses (P x) i ≤ e i + 1 := by
    have hm := he i
    simp only [minimum, if_neg hi, add_zero] at hm
    have ho := other_arcs hp hc i x
    omega
  have hmiss (i : I) (hi : i ∉ D) : uses (P x) i < n := by
    have hl : e i ≤ ∑ j, e j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
    have := hu i hi
    omega
  obtain ⟨s, hs, hz⟩ := step_choice (P x) a D hmiss
  let F := D.filter fun i => uses (P x) i ≠ 0
  have hf : F.card ≤ 1 := one_matched_rail hR htri hd (hp x) s hs hz
  have heach (i : I) : uses (P x) i ≤ e i + 1 + if i ∈ F then n else 0 := by
    by_cases hi : i ∈ D
    · by_cases h0 : uses (P x) i = 0
      · simp [h0]
      · have ht : i ∈ F := mem_filter.mpr ⟨hi, h0⟩
        rw [if_pos ht]
        exact (uses_le _ _).trans (Nat.le_add_left _ _)
    · exact (hu i hi).trans (Nat.le_add_right _ _)
  have hsum := sum_le_sum (s := univ) fun i _ => heach i
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul,
    smul_eq_mul, mul_one, card_univ, filter_mem_eq_inter, univ_inter] at hsum
  have hfn : F.card * n ≤ n := by simpa using Nat.mul_le_mul_right n hf
  unfold lengthOf
  omega

theorem route_stability (hs : Simple R) (hR : ∀ p, p.1 ≠ (R p).1) (htri : ∀ p, R (R (R p)) = p)
    {x y : City I n} {P Q : Steps I n}
    (h : Route R x y P) (g : Route R x y Q) (hp : 8 * lengthOf P < 11 * n) (i : I) :
    4 * lengthOf P + uses P i ≤ 4 * lengthOf Q + uses Q i := by
  by_cases he : P = Q
  · rw [he]
  have hd := distinct_routes hR htri hs h g he
  have hu := uses_le P i
  omega

#print axioms short_route
#print axioms route_stability

end
end RailBridge.Subdivision
