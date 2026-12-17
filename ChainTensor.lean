import ChainProduct
import TensorBudget

/-!
The product of the two chain moments preserves positive semidefiniteness.
-/

namespace TerminalChains

open Finset Localizing Matrix

noncomputable section

variable {V : Type} [DecidableEq V]

/-- The product of two local moments on opposite chain sides. -/
def joint (τ : V → V) (z : Bool) (a b : Finset (V × V) → ℝ)
    (S : Finset ((Bool × V) × (Bool × V))) : ℝ := by
  classical
  exact if allowed τ S then
    a (localSet τ S z) * b (localSet τ S (!z))
  else 0

private theorem allowed_union (τ : V → V)
    (A B : Finset ((Bool × V) × (Bool × V))) :
    allowed τ (A ∪ B) ↔ allowed τ A ∧ allowed τ B := by
  constructor
  · intro h
    exact ⟨fun e he => h e (mem_union_left B he),
      fun e he => h e (mem_union_right A he)⟩
  · rintro ⟨hA, hB⟩ e he
    rcases mem_union.mp he with he | he
    · exact hA e he
    · exact hB e he

private theorem localSet_union (τ : V → V)
    (A B : Finset ((Bool × V) × (Bool × V))) (z : Bool) :
    localSet τ (A ∪ B) z = localSet τ A z ∪ localSet τ B z := by
  simp [localSet, CliqueMoments.localPairs, filter_union, image_union]

/-- A product of two positive semidefinite local moments is positive semidefinite. -/
theorem joint_psd {d : ℕ} (τ : V → V) (z : Bool)
    {a b : Finset (V × V) → ℝ}
    (ha : PSD d a) (hb : PSD d b) :
    PSD d (joint τ z a b) := by
  classical
  intro T _ R y hR
  let A : T → Finset (V × V) := fun i => localSet τ (R i) z
  let B : T → Finset (V × V) := fun i => localSet τ (R i) (!z)
  let c : T → ℝ := fun i => if allowed τ (R i) then y i else 0
  let MA : Matrix T T ℝ := Matrix.of fun i j => a (A i ∪ A j)
  let MB : Matrix T T ℝ := Matrix.of fun i j => b (B i ∪ B j)
  have hAcard : ∀ i, (A i).card ≤ d := fun i =>
    (localSet_card_le τ (R i) z).trans (hR i)
  have hBcard : ∀ i, (B i).card ≤ d := fun i =>
    (localSet_card_le τ (R i) (!z)).trans (hR i)
  have hMA : MA.PosSemidef := by
    constructor
    · ext i j
      simp only [MA, Matrix.of_apply, conjTranspose_apply, star_trivial]
      rw [union_comm]
    · intro x
      have hx := ha T A x hAcard
      simp only [dotProduct, mulVec, star_trivial, MA, Matrix.of_apply, mul_sum]
      calc
        0 ≤ ∑ i : T, ∑ j : T, x i * x j * a (A i ∪ A j) := hx
        _ = ∑ i : T, ∑ j : T, x i * (a (A i ∪ A j) * x j) := by
          refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
          ring
  have hMB : MB.PosSemidef := by
    constructor
    · ext i j
      simp only [MB, Matrix.of_apply, conjTranspose_apply, star_trivial]
      rw [union_comm]
    · intro x
      have hx := hb T B x hBcard
      simp only [dotProduct, mulVec, star_trivial, MB, Matrix.of_apply, mul_sum]
      calc
        0 ≤ ∑ i : T, ∑ j : T, x i * x j * b (B i ∪ B j) := hx
        _ = ∑ i : T, ∑ j : T, x i * (b (B i ∪ B j) * x j) := by
          refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
          ring
  have hHad := TensorBudget.posSemidef_hadamard hMA hMB
  have hnonneg := TensorBudget.quadratic_nonneg hHad c
  have heq :
      (∑ i : T, ∑ j : T, y i * y j * joint τ z a b (R i ∪ R j)) =
        ∑ i : T, ∑ j : T, c i * c j * (MA.hadamard MB) i j := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hi : allowed τ (R i) <;> by_cases hj : allowed τ (R j)
    · simp [joint, allowed_union, localSet_union, A, B, c, MA, MB, hi, hj,
        Matrix.hadamard_apply]
    · have hij : ¬ allowed τ (R i ∪ R j) := by
        rw [allowed_union]
        simp [hj]
      simp [joint, hij, c, hi, hj]
    · have hij : ¬ allowed τ (R i ∪ R j) := by
        rw [allowed_union]
        simp [hi]
      simp [joint, hij, c, hi, hj]
    · have hij : ¬ allowed τ (R i ∪ R j) := by
        rw [allowed_union]
        simp [hi, hj]
      simp [joint, hij, c, hi, hj]
  rw [heq]
  exact hnonneg

/-- A positive semidefinite local moment gives a positive semidefinite chain moment. -/
theorem chainMoment_psd {d : ℕ} (τ : V → V)
    {m : Finset (V × V) → ℝ} (hm : PSD d m) :
    PSD d (chainMoment τ m) := by
  have h := joint_psd τ false hm hm
  simpa [joint, chainMoment, mul_comm] using h

#print axioms joint_psd
#print axioms chainMoment_psd

end

end TerminalChains
