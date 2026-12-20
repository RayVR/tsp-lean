import MissedRank

/-!
# Cycle balance

The sum of `d` is equal to the total weight of empty sets.
Contraction maps on `U` give a label sum that is equal to the sum of `b`.
-/

namespace RailBridge

open Finset

variable {R V E : Type} [Fintype R] [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E]

/-- The sum of `d` is equal to the weight of empty sets, and contraction maps on `U` give the sum of `b`. -/
theorem cycle_balance (U : R → Finset V) (T : R → Finset E)
    (p : R → ℝ) (hp1 : ∑ s, p s = 1)
    (a b : E → ℝ) (d : V → ℝ)
    (hT : ∀ s, (T s).card = (U s).card)
    (ha : ∑ i, a i = (Fintype.card V : ℝ) / 2)
    (hb : ∀ i, b i = (4/3) * a i - (∑ s, if i ∈ T s then p s else 0) / 2)
    (hdef : ∀ i, d i = 1/3 - (∑ s, if i ∈ U s then p s else 0) / 2)
    (hbalance : (∑ s, p s * ((U s).card : ℝ)) +
      2 * (∑ s, if U s = ∅ then p s else 0) = (2/3) * Fintype.card V) :
    (∑ i, d i) = (∑ s, if U s = ∅ then p s else 0) ∧
    ∃ f : R → V → V,
      (∀ s, ∀ i ∈ U s, ∀ j ∈ U s, f s i = f s j) ∧
      (∑ i, b i) = ∑ s, p s * (((univ.image (f s)).card - 1 : ℕ) : ℝ) := by
  have hUsum : (∑ i : V, ∑ s, if i ∈ U s then p s else 0) =
      ∑ s, p s * ((U s).card : ℝ) := by
    simpa [Use] using RailBridge.use_sum p U univ
  have hTsum : (∑ i : E, ∑ s, if i ∈ T s then p s else 0) =
      ∑ s, p s * ((U s).card : ℝ) := by
    simpa [Use, hT] using RailBridge.use_sum p T univ
  constructor
  · have hdsum : (∑ i : V, d i) =
        (Fintype.card V : ℝ) * (1 / 3) -
        (∑ i : V, ∑ s, if i ∈ U s then p s else 0) / 2 := by
      simp_rw [hdef]
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_div]
    linarith
  · choose f hf hcard using fun s => contract_count (U s)
    refine ⟨f, hf, ?_⟩
    have hbsum : (∑ i : E, b i) =
        (4 / 3) * (∑ i : E, a i) -
        (∑ i : E, ∑ s, if i ∈ T s then p s else 0) / 2 := by
      simp_rw [hb]
      rw [sum_sub_distrib, ← mul_sum, ← sum_div]
    have hterm : ∀ s : R,
        p s * (((univ.image (f s)).card - 1 : ℕ) : ℝ) =
        p s * (Fintype.card V : ℝ) - p s * ((U s).card : ℝ) -
        (if U s = ∅ then p s else 0) := by
      intro s
      have hcast :
          (((univ.image (f s)).card - 1 : ℕ) : ℝ) +
          (if U s = ∅ then (1 : ℝ) else 0) =
          (Fintype.card V : ℝ) - ((U s).card : ℝ) := by
        have hnat :
            ((((univ.image (f s)).card - 1 : ℕ) + (if U s = ∅ then 1 else 0) : ℕ) : ℝ) =
            ((Fintype.card V - (U s).card : ℕ) : ℝ) := by
          exact_mod_cast hcard s
        rw [Nat.cast_add, Nat.cast_sub (card_le_univ (U s))] at hnat
        by_cases hU : U s = ∅
        · simpa [hU] using hnat
        · simpa [hU] using hnat
      rw [eq_sub_of_add_eq hcast]
      by_cases hU : U s = ∅ <;> simp [hU] <;> ring
    have hrhs : (∑ s, p s * (((univ.image (f s)).card - 1 : ℕ) : ℝ)) =
        (Fintype.card V : ℝ) - (∑ s, p s * ((U s).card : ℝ)) -
        (∑ s, if U s = ∅ then p s else 0) := by
      simp_rw [hterm]
      rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, hp1, one_mul]
    linarith

#print axioms cycle_balance

end RailBridge
