import CopyMatching

/-!
# Zero internal weight on vertex copies

A vertex set has zero internal weight and full row sums on the vertex matrix.
Thus, the matrix on vertex copies has zero weight on each pair of copies in this set.
-/

namespace OddMatching

open Finset FractionalCuts

/-- If a vertex set has full row sums and zero internal weight, each pair of copies in this set has zero weight. -/
theorem copy_no_internal {V : Type} [Fintype V] [DecidableEq V]
    (z : V → V → ℝ) (m : V → ℕ)
    (Y : (Σ v, Fin (m v)) → (Σ v, Fin (m v)) → ℝ) (hY : Point Y)
    (hc : ∀ c : V → V → ℝ, (∀ i, c i i = 0) →
      objective (fun p q => c p.1 q.1) Y = objective c z)
    (Q : Finset V) (hq : ∀ v ∈ Q, (∑ j, z v j) = 2 * m v)
    (hz : ∀ v ∈ Q, ∀ w ∈ Q, z v w = 0) :
    ∀ p q, p.1 ∈ Q → q.1 ∈ Q → Y p q = 0 := by
  let c : V → V → ℝ := fun i j => if i ∈ Q ∧ j ∉ Q then 1 else 0
  let S : Finset (Σ v, Fin (m v)) := univ.filter fun p => p.1 ∈ Q
  have hobj : objective (fun p q => c p.1 q.1) Y = objective c z :=
    hc c fun i => by simp [c]
  have hout : (∑ p, ∑ q, c p.1 q.1 * Y p q) = ∑ i, ∑ j, c i j * z i j := by
    unfold objective at hobj
    linarith
  have hcut : cutWeight Y S = ∑ p, ∑ q, c p.1 q.1 * Y p q := by
    unfold cutWeight crossWeight
    have hmem : ∀ (T : Finset (Σ v, Fin (m v))) (f : (Σ v, Fin (m v)) → ℝ),
        ∑ p ∈ T, f p = ∑ p, if p ∈ T then f p else 0 := fun T f => by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    rw [hmem S]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : p.1 ∈ Q
    · rw [if_pos (by simp [S, hp]), hmem Sᶜ]
      refine sum_congr rfl fun q _ => ?_
      by_cases hq' : q.1 ∈ Q <;> simp [S, c, hp, hq']
    · simp [S, c, hp]
  have hcard : 2 * (S.card : ℝ) = ∑ i, if i ∈ Q then 2 * (m i : ℝ) else 0 := by
    have hS : (S.card : ℝ) = ∑ p : Σ v, Fin (m v), if p.1 ∈ Q then (1 : ℝ) else 0 := by
      simp only [S, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [hS, Fintype.sum_sigma, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ Q <;> simp [hi, mul_comm]
  have hrz : (∑ i, ∑ j, c i j * z i j) = ∑ i, if i ∈ Q then 2 * (m i : ℝ) else 0 := by
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ Q
    · rw [if_pos hi, ← hq i hi]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ Q
      · simp [c, hi, hj, hz i hi j hj]
      · simp [c, hi, hj]
    · simp [c, hi]
  have hzero : crossWeight Y S S = 0 := by
    linarith [cutWeight_eq_two_mul_card_sub hY.row S]
  intro p q hp hq'
  have hrow0 : ∑ r ∈ S, Y p r = 0 :=
    (sum_eq_zero_iff_of_nonneg fun r _ => sum_nonneg fun s _ => hY.nonneg r s).mp
      hzero p (by simp [S, hp])
  exact (sum_eq_zero_iff_of_nonneg fun r _ => hY.nonneg p r).mp hrow0 q (by simp [S, hq'])

#print axioms copy_no_internal

end OddMatching
