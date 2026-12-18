import RepairTours

/-!
# Two copies of each state suffice

Integral total edge budgets and integral counts of the parity states give
a repair on two copies of each state. Even residual budgets need only one copy.
-/

namespace RailBridge

open Finset TSPRealTours

noncomputable section

variable {I V E : Type} [Fintype I] [Fintype E] [DecidableEq E]
    {g : E → V × V} {S : I → Finset E} {b : E → ℕ}

variable [Fintype V] [DecidableEq V] [Nonempty V]

theorem parity_counts_iff (hall : Connected g univ) :
    ParityBounds g S (fun _ => 1) (fun e => b e) ↔
    ∀ P, (∑ e ∈ P, copies S e) + 2 * (∑ i, repairRank g (S i) P) ≤ ∑ e ∈ P, b e := by
  have heq (P : Finset E) (h : I → V → V) :
      (∑ i, (1 : ℝ) * (((S i ∩ P).card : ℝ) +
        2 * (((univ.image (h i)).card - 1 : ℕ) : ℝ))) =
      (((∑ e ∈ P, copies S e) + 2 * ∑ i, ((univ.image (h i)).card - 1) : ℕ) : ℝ) := by
    rw [copies_sum]
    simp only [one_mul, sum_add_distrib, ← mul_sum, Nat.cast_add, Nat.cast_mul,
      Nat.cast_sum, Nat.cast_ofNat]
  constructor
  · intro h P
    choose f hf hr using fun i => repair_rank_labels hall (S i) P
    have hP := h P f hf
    rw [heq] at hP
    simp only [hr] at hP
    exact_mod_cast hP
  · intro h P f hf
    rw [heq]
    have hle := sum_le_sum (s := univ) fun i _ =>
      labels_le_repair_rank (s := S i) (P := P) hall (f i) (hf i)
    have hp := h P
    rw [← Nat.cast_sum]
    exact_mod_cast (show (∑ e ∈ P, copies S e) + 2 * ∑ i, ((univ.image (f i)).card - 1)
      ≤ ∑ e ∈ P, b e by omega)

private theorem repair_available (hall : Connected g univ)
    (hb : ParityBounds g S (fun _ => 1) (fun e => b e)) :
    (∀ e, copies S e ≤ b e) ∧
    ∀ P, 2 * (∑ i, repairRank g (S i) P) ≤ ∑ e ∈ P, (b e - copies S e) := by
  have hh := (parity_counts_iff hall).mp hb
  have hc (e : E) : copies S e ≤ b e := by
    have := hh {e}
    rw [sum_singleton, sum_singleton] at this
    omega
  refine ⟨hc, fun P => ?_⟩
  have heq : (∑ e ∈ P, copies S e) + (∑ e ∈ P, (b e - copies S e)) = ∑ e ∈ P, b e := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun e _ => Nat.add_sub_of_le (hc e)
  have := hh P
  omega

omit [Nonempty V] in
theorem repair_twice [Nontrivial V] (r : V) (hall : Connected g univ)
    (he : ∀ i, EvenState g (S i))
    (hb : ParityBounds g S (fun _ => 1) (fun e => b e)) :
    ∃ l : Bool × I → List V, (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
      (∀ u v, 0 ≤ c u v) → (∀ u v z, c u z ≤ c u v + c v z) →
      (∑ i, pathCost c r (l i) r) ≤ 2 * ∑ e, (b e : ℝ) * c (g e).1 (g e).2 := by
  obtain ⟨hc, hr⟩ := repair_available hall hb
  let T := fun a : Bool × I => S a.2
  have hcnt (e) : copies T e = 2 * copies S e := by
    simp only [copies, T, Fintype.sum_prod_type, Fintype.sum_bool, two_mul]
  have hc' (e) : copies T e ≤ 2 * b e := by
    rw [hcnt]
    exact Nat.mul_le_mul_left _ (hc e)
  have hr' (P : Finset E) : (∑ a, repairRank g (T a) P) ≤ ∑ e ∈ P, (2 * b e - copies T e) / 2 := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    rw [← two_mul]
    refine (hr P).trans ?_
    refine sum_le_sum fun e _ => ?_
    have hh := hcnt e
    omega
  obtain ⟨l, ht, hl⟩ := repair_tours (b := fun e => 2 * b e) (S := T)
    r hall (fun a => he a.2) hc' hr'
  refine ⟨l, ht, fun c hs hd hn htri => ?_⟩
  simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_sum, mul_assoc] using hl c hs hd hn htri

omit [Nonempty V] in
theorem repair_once [Nontrivial V] (r : V) (hall : Connected g univ)
    (he : ∀ i, EvenState g (S i))
    (hb : ParityBounds g S (fun _ => 1) (fun e => b e))
    (hev : ∀ e, Even (b e - copies S e)) :
    ∃ l : I → List V, (∀ i, IsTour r (l i)) ∧
      ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
      (∀ u v, 0 ≤ c u v) → (∀ u v z, c u z ≤ c u v + c v z) →
      (∑ i, pathCost c r (l i) r) ≤ ∑ e, (b e : ℝ) * c (g e).1 (g e).2 := by
  obtain ⟨hc, hr⟩ := repair_available hall hb
  apply repair_tours r hall he hc
  intro P
  have hmul : 2 * (∑ e ∈ P, (b e - copies S e) / 2) = ∑ e ∈ P, (b e - copies S e) := by
    rw [mul_sum]
    exact sum_congr rfl fun e _ => Nat.mul_div_cancel' (even_iff_two_dvd.mp (hev e))
  have := hr P
  omega

#print axioms parity_counts_iff
#print axioms repair_twice
#print axioms repair_once

end
end RailBridge
