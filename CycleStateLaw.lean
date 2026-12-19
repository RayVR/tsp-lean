import RepairRing
import RingStates

/-!
# Cycle state law on a ring of blocks

A ring of unit-sum state weights on connected blocks gives a metric tour.
The proof selects a block `b` with the minimum weighted internal cost.
The flow selects one state for each block.
Only the endpoints at `b` can disagree.
Endpoint repair on the cycle gives a metric tour.
The tour cost is not more than the sum of `1 + 1 / n` times the weighted internal cost and the weighted bridge cost.
-/

namespace RailBridge

open Finset

/-- Give a metric tour from compatible unit-sum state weights on a ring of blocks.
The tour cost is not more than the sum of `1 + 1 / n` times the weighted internal cost and the weighted bridge cost. -/
theorem ring_law {n : ℕ} [NeZero n] {V : Type} {I E : Fin n → Type}
    [Fintype V] [DecidableEq V] [Nontrivial V]
    [∀ i, Fintype (I i)] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (r : V) (block : V → Fin n) (μ : ∀ i, I i → ℝ)
    (L R Q : ∀ i, I i → V) (g : ∀ i, I i → E i → V × V)
    (hp : ∀ i s, 0 ≤ μ i s) (hu : ∀ i, ∑ s, μ i s = 1)
    (hR : ∀ i s, 0 < μ i s → block (R i s) = i)
    (hQ : ∀ i s, 0 < μ i s → block (Q i s) = i + 1)
    (he : ∀ i s, 0 < μ i s → ∀ f : V → ZMod 2,
      (∑ e, (f (g i s e).1 + f (g i s e).2)) = f (L i s) + f (R i s))
    (hc : ∀ i s, 0 < μ i s → ∀ f : V → Bool,
      (∀ e, f (g i s e).1 = f (g i s e).2) → ∀ v, block v = i → f (L i s) = f v)
    (hf : ∀ i a, (∑ s, if Q i s = a then μ i s else 0) =
      ∑ s, if L (i + 1) s = a then μ (i + 1) s else 0)
    {c : V → V → ℝ} (hs : ∀ u v, c u v = c v u) (hz : ∀ u, c u u = 0)
    (ht : ∀ u v w, c u w ≤ c u v + c v w) :
    ∃ l, TSPRealTours.IsTour r l ∧ TSPRealTours.pathCost c r l r ≤
      (1 + 1 / (n : ℝ)) * (∑ i, ∑ s, μ i s * (∑ e, c (g i s e).1 (g i s e).2)) +
      (∑ i, ∑ s, μ i s * c (R i s) (Q i s)) := by
  let intCost : ∀ i, I i → ℝ := fun i s => ∑ e, c (g i s e).1 (g i s e).2
  let H : Fin n → ℝ := fun i => ∑ s, μ i s * intCost i s
  obtain ⟨b, -, hb_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n)) H Finset.univ_nonempty
  have hnb : (n : ℝ) * H b ≤ ∑ i : Fin n, H i := by
    calc
      (n : ℝ) * H b = ∑ _i : Fin n, H b := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i : Fin n, H i := Finset.sum_le_sum fun i _ => hb_min i (Finset.mem_univ i)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hHb : H b ≤ (1 / (n : ℝ)) * ∑ i : Fin n, H i := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hn_pos]
    linarith
  let d : ∀ i, I i → ℝ := fun i s =>
    intCost i s + c (R i s) (Q i s) + if i = b then intCost i s else 0
  obtain ⟨t, hmatch, hpos, hcost⟩ :=
    PrismBarrier.state_flow_dep b μ d L Q hp hu (fun i a _ => hf i a)
  obtain ⟨l, htour, htour_cost⟩ :=
    repair_ring r b block
      (fun i => L i (t i)) (fun i => R i (t i)) (fun i => Q i (t i)) (fun i => g i (t i))
      (fun i => hR i (t i) (hpos i)) (fun i => hQ i (t i) (hpos i))
      (fun i => he i (t i) (hpos i)) (fun i => hc i (t i) (hpos i)) hmatch
  have hd_left :
      (∑ i, (intCost i (t i) + c (R i (t i)) (Q i (t i)))) + intCost b (t b) =
        ∑ i, d i (t i) := by
    simp only [d, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  have hd_right :
      (∑ i, ∑ s, μ i s * d i s) =
        (∑ i, H i) + (∑ i, ∑ s, μ i s * c (R i s) (Q i s)) + H b := by
    have hsplit : ∀ i : Fin n,
        (∑ s, μ i s * d i s) =
          H i + (∑ s, μ i s * c (R i s) (Q i s)) + if i = b then H i else 0 := by
      intro i
      simp only [d, H, mul_add, sum_add_distrib, mul_ite, mul_zero]
      congr 1
      by_cases hi : i = b
      · simp [hi]
      · simp [hi]
    simp_rw [hsplit]
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  refine ⟨l, htour, ?_⟩
  have h1 := htour_cost c hs hz ht
  change TSPRealTours.pathCost c r l r ≤
      (∑ i, (intCost i (t i) + c (R i (t i)) (Q i (t i)))) + intCost b (t b) at h1
  have h2 : TSPRealTours.pathCost c r l r ≤
      (∑ i, H i) + (∑ i, ∑ s, μ i s * c (R i s) (Q i s)) + H b := by
    linarith [h1, hd_left, hcost, hd_right]
  have h3 : (∑ i, H i) + (∑ i, ∑ s, μ i s * c (R i s) (Q i s)) + H b ≤
      (1 + 1 / (n : ℝ)) * (∑ i, H i) + (∑ i, ∑ s, μ i s * c (R i s) (Q i s)) := by
    linarith [hHb]
  exact h2.trans h3

#print axioms ring_law

end RailBridge
