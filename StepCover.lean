import HeightSets
import CliqueParity

/-!
# Step cover
-/

namespace FractionalCuts

open Finset CutObjectives
open scoped Classical

noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V]
variable {x : V → V → ℝ} {B : I → Finset (Finset V)}
variable {p : I → ℕ} {z : V → ℝ}

namespace PathConfiguration

/-- A missing column cut selects a missing discrete step. -/
theorem step_cover (h : PathConfiguration B p z) (i : I) (t : ℝ)
    (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    (if missing x (heightSet z t) (covered (B i)) then (1 : ℝ) else 0) ≤
      gapWeight (p i) (gapSteps x z (covered (B i)) (p i)) t := by
  classical
  let q := ⌊t * (p i : ℝ)⌋₊
  have hp : 0 < (p i : ℝ) := Nat.cast_pos.mpr (h.positive i)
  have hmul : 0 ≤ t * (p i : ℝ) := mul_nonneg ht.1 hp.le
  have hq_le : (q : ℝ) ≤ t * p i := Nat.floor_le hmul
  have hq_succ : t * (p i : ℝ) < q + 1 := Nat.lt_floor_add_one _
  have hq_lt : q < p i := by
    apply (Nat.floor_lt hmul).mpr
    simpa using (mul_lt_mul_right hp).mpr ht.2
  let j : Fin (p i) := ⟨q, hq_lt⟩
  have hj_lower : (j.val : ℝ) / p i ≤ t := by
    apply (div_le_iff₀ hp).mpr
    simpa [j, q] using hq_le
  have hj_upper : t < ((j.val : ℝ) + 1) / p i := by
    apply (lt_div_iff₀ hp).mpr
    simpa [j, q] using hq_succ
  have hmem (v : V) (hv : v ∈ covered (B i)) :
      v ∈ heightSet z t ↔ v ∈ heightSet z ((j.val : ℝ) / p i) := by
    obtain ⟨s, hs⟩ := h.height_mem i hv
    simp only [heightSet, mem_filter, mem_univ, true_and, hs]
    constructor
    · intro hst
      have hs_mul : (s.val : ℝ) ≤ t * p i := (div_le_iff₀ hp).mp hst
      have hs_succ : (s.val : ℝ) < q + 1 := hs_mul.trans_lt hq_succ
      have hs_nat : s.val < q + 1 := by exact_mod_cast hs_succ
      have hsq : s.val ≤ q := by omega
      apply (div_le_div_iff_of_pos_right hp).mpr
      exact_mod_cast hsq
    · intro hsj
      have hsq : (s.val : ℝ) ≤ q := by
        exact (div_le_div_iff_of_pos_right hp).mp (by simpa [j] using hsj)
      apply (div_le_iff₀ hp).mpr
      exact hsq.trans hq_le
  have hcut :
      internalAcross (heightSet z t) (covered (B i)) =
        internalAcross (heightSet z ((j.val : ℝ) / p i)) (covered (B i)) := by
    funext u v
    by_cases huv : u ∈ covered (B i) ∧ v ∈ covered (B i)
    · simp [internalAcross, huv, delta, hmem u huv.1, hmem v huv.2]
    · simp [internalAcross, huv]
  by_cases hm : missing x (heightSet z t) (covered (B i))
  · have hj : j ∈ gapSteps x z (covered (B i)) (p i) := by
      simp only [gapSteps, mem_filter, mem_univ, true_and]
      rw [← hcut]
      exact hm.2
    have hterm :
        (if (j.val : ℝ) / p i ≤ t ∧ t < ((j.val : ℝ) + 1) / p i then
            (1 : ℝ) else 0) = 1 := by
      simp [hj_lower, hj_upper]
    simp only [hm, if_true, gapWeight]
    calc
      1 = (if (j.val : ℝ) / p i ≤ t ∧
          t < ((j.val : ℝ) + 1) / p i then (1 : ℝ) else 0) := hterm.symm
      _ ≤ ∑ a ∈ gapSteps x z (covered (B i)) (p i),
          if (a.val : ℝ) / p i ≤ t ∧ t < ((a.val : ℝ) + 1) / p i then
            (1 : ℝ) else 0 := by
        exact single_le_sum
          (f := fun a : Fin (p i) ↦
            if (a.val : ℝ) / p i ≤ t ∧ t < ((a.val : ℝ) + 1) / p i then
              (1 : ℝ) else 0)
          (fun _ _ ↦ by positivity) hj
  · rw [if_neg hm]
    unfold gapWeight
    apply sum_nonneg
    intro a ha
    by_cases hstep : (a.val : ℝ) / p i ≤ t ∧
      t < ((a.val : ℝ) + 1) / p i <;> simp [hstep]

#print axioms PathConfiguration.step_cover

end PathConfiguration

end

end FractionalCuts
