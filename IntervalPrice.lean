import IntervalDiameter
import ArmDeficit

/-!
# A bound from the width of the interval cover

A zero-price edge joins intervals that intersect.
The width bound gives a minimum error on each edge of positive price.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

/-- The total price deficit bounds the cost shortfall when the two sides have different sizes. -/
theorem interval_price_bound (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V)
    (k : ℕ) (L : Multiset (Finset V)) (q p : V → ℕ)
    (f : V → V → ℕ) (hfs : ∀ i j, f i j = f j i)
    (hf : objective (fun i j => (f i j:ℝ)) (used U) < 2)
    (hlow : ∀ x, SubtourFeasible x → 1 < objective (fun i j => (f i j:ℝ)) x)
    (u : ℕ) (hsum : k*(∑ v, p v) = (∑ v, q v) + u)
    (hneq : 2 * (univ.filter fun i => k*p i < q i).card ≠ Fintype.card V) :
    let s := fun i => (q i:ℝ) - k*(p i:ℝ)
    (∀ i j, (armError k q (lengthSum L) i j : ℝ) + lengthSum L i j + s i + s j =
      2*k*(f i j:ℝ)) →
    6*(k:ℝ) + 3*u*(2-objective (fun i j => (f i j:ℝ)) (used U)) ≤
      6*(u:ℝ) + 3*k*(2-objective (fun i j => (f i j:ℝ)) (used U)) +
      weigh U (triError k q (lengthSum L)) ∧
    ∀ i j, lengthSum L i j + q i + q j ≤ k * (p i + p j) + 2 * u * f i j := by
  intro s hc
  let b := fun i => k * p i
  have hsum' : (∑ v, b v) = (∑ v, q v) + u := by unfold b; rw [← mul_sum,hsum]
  have he (i j) (h : f i j = 0) : lengthSum L i j + q i + q j ≤ b i + b j := by
    have ht := hc i j
    rw [h,Nat.cast_zero,mul_zero] at ht
    have hx : (lengthSum L i j:ℝ) + q i + q j ≤ (k:ℝ)*p i + (k:ℝ)*p j := by
      dsimp only [s] at ht
      linarith only [ht,Nat.cast_nonneg (α := ℝ) (armError k q (lengthSum L) i j)]
    unfold b
    exact_mod_cast hx
  have hraw (i j) : lengthSum L i j + q i + q j ≤ k * (p i + p j) + 2 * u := by
    obtain ⟨z⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    have h := interval_diameter hu hn L q b f hfs hf hlow he u hsum' z i j
    dsimp only [b] at h
    rw [Nat.mul_add]
    rw [if_neg hneq] at h
    omega
  have hd (i j) (_ : 0 < f i j) :
      (lengthSum L i j:ℝ) + s i + s j ≤ 2*(u:ℝ) := by
    have ht := Nat.cast_le (α := ℝ) |>.mpr (hraw i j)
    push_cast at ht
    dsimp only [s]
    linarith only [ht]
  have h := residual_error_bound hu k q (lengthSum L) f s hc (2*(u:ℝ)) (by positivity) hd
  refine ⟨?_,?_⟩
  · linear_combination h/2
  intro i j
  by_cases hz0 : f i j = 0
  · simpa only [b,Nat.mul_add,hz0,mul_zero,add_zero] using he i j hz0
  exact (hraw i j).trans (Nat.add_le_add_left
    (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hz0)) _)

#print axioms interval_price_bound


end
end HalfCuts
