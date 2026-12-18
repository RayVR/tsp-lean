import ThresholdResidual
import TriangleBudget

/-!
# Price parity and split slack

The distance of a leaf length to the nearest multiple of `2k`
counts the levels at which the price is odd.
A level with unequal parities costs one more unit of the deficit.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

omit [Fintype V] [DecidableEq V] in
/-- Count the odd prices at a vertex in one period. -/
theorem threshold_odd_sum {k : ℕ} (hk : 0 < k) (q : V → ℕ) (i : V) :
    (∑ a ∈ range k, thresholdPrice k q a i % 2) = residue (2*k) (q i) := by
  let r := q i % (2*k)
  have hr := Nat.mod_lt (q i) (show 0 < 2*k by omega)
  have hle : residue (2*k) (q i) ≤ k := by unfold residue; omega
  calc
    _ = ∑ a ∈ range k, if a < residue (2*k) (q i) then 1 else 0 := by
      apply sum_congr rfl
      intro a ha
      have ha' := mem_range.mp ha
      change (2 * (q i / (2*k)) + ((if a < r then 1 else 0) +
        if 2*k ≤ r+a then 1 else 0)) % 2 = if a < min r (2*k-r) then 1 else 0
      split <;> split <;> split <;> omega
    _ = _ := by
      rw [← sum_filter]
      have heq : (range k).filter (fun a => a < residue (2*k) (q i)) =
          range (residue (2*k) (q i)) := by
        ext a
        simp only [mem_filter,mem_range]
        omega
      simp [heq]

/-- A violation requires two full periods plus the spread of the leaf residues. -/
theorem threshold_spread
    (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V) {k : ℕ} (hk : 0 < k)
    (q : V → ℕ) (L : Multiset (Finset V))
    (hL : ∀ S ∈ L, S.Nonempty ∧ S ≠ univ)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hbad : objective (fun i j => (armPrice k q (lengthSum L) i j : ℝ)) (used U) <
      (((L.card + ∑ i, q i) ⌈/⌉ k : ℕ) : ℝ))
    (i j : V) :
    2*k + residue (2*k) (q i) ≤ L.card +
      (k * ((L.card + ∑ v, q v) ⌈/⌉ k) - (L.card + ∑ v, q v)) + residue (2*k) (q j) := by
  let M := (L.card + ∑ v, q v) ⌈/⌉ k
  have hpoint (a : ℕ) (ha : a ∈ range k) :
      (∑ v, thresholdPrice k q a v) + 2 + thresholdPrice k q a i % 2 ≤
        M + thresholdPrice k q a j % 2 := by
    have h := threshold_sum_add_two_le hu hn hk q L hL he hbad a (mem_range.mp ha)
    by_cases heq : (∑ v, thresholdPrice k q a v) + 2 = M
    · have hp := (HalfCuts.TripleWeights.price_residual hu hn hk q L hL he hbad _
        (thresholdPrice_pair hk q (lengthSum L) he (mem_range.mp ha)) heq).1 i j
      rw [heq,hp]
    unfold M at heq ⊢
    omega
  have hsum := sum_le_sum hpoint
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,
    thresholdPrice_sum hk q,threshold_odd_sum hk q i,threshold_odd_sum hk q j] at hsum
  simp only [sum_const,card_range,smul_eq_mul] at hsum
  unfold M at hsum
  omega

/-- The split bonus, the price variation and the error all use the same gap. -/
theorem threshold_triangle_budget
    (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V) {k : ℕ} (hk : 0 < k)
    (q : V → ℕ) (L : Multiset (Finset V))
    (hL : ∀ S ∈ L, S.Nonempty ∧ S ≠ univ)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hbad : objective (fun i j => (armPrice k q (lengthSum L) i j : ℝ)) (used U) <
      (((L.card + ∑ i, q i) ⌈/⌉ k : ℕ) : ℝ))
    (i j : V) :
    weigh U (triError k q (lengthSum L)) + totalSpare U L + 2*k +
      (residue (2*k) (q i) : ℝ) <
      4 * ((k * ((L.card + ∑ v, q v) ⌈/⌉ k) - (L.card + ∑ v, q v) : ℕ) : ℝ) +
        residue (2*k) (q j) := by
  have hh := Nat.cast_le (α := ℝ) |>.mpr (threshold_spread hu hn hk q L hL he hbad i j)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh
  linarith only [hh,triangle_budget hu hk q L he hbad]

#print axioms threshold_spread
#print axioms threshold_triangle_budget


end
end HalfCuts
