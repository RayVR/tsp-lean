import FactorSupport
import FactorPoint
import MatchingDecomposition

/-!
# A two-factor mixture from a degree-two point

The atom decomposition gives two-factors with the initial edge marginals.
-/

namespace FactorGadget

open Finset FractionalCuts OddMatching
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A perfect matching point on the ports gives a mixture of simple two-factors. -/
theorem twoFactor_mixture {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hm : Point (lift x)) :
    x ∈ convexHull ℝ {y | TwoFactor y} := by
  rcases hm.mixture with
    ⟨I, hI, p, M, hp, hsum, hM, hvalue⟩
  have hpositive : ∃ i, 0 < p i := by
    by_contra h
    push_neg at h
    have hz (i : I) : p i = 0 := le_antisymm (h i) (hp i)
    simp [hz] at hsum
  obtain ⟨i0, hi0⟩ := hpositive
  have hatom_zero (i : I) (hi : 0 < p i) (u v : Slot V)
      (hlift : lift x u v = 0) : M i u v = 0 := by
    have hnonneg (j : I) : 0 ≤ p j * M j u v :=
      mul_nonneg (hp j) ((hM j).nonneg u v)
    have hle : p i * M i u v ≤ ∑ j, p j * M j u v :=
      Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)
    rw [hvalue u v, hlift] at hle
    nlinarith [(hM i).nonneg u v]
  have hfactor (i : I) (hi : 0 < p i) : TwoFactor (factor (M i)) := by
    apply factor_twoFactor (hM i)
    · intro a w hw
      apply hatom_zero i hi
      simpa [slot0] using lift_slot0_support hx a w hw
    · intro a w hw
      apply hatom_zero i hi
      simpa [slot1] using lift_slot1_support hx a w hw
    · intro a b hab w hw
      apply hatom_zero i hi
      simpa [port] using lift_port_support hx hab w hw
  let Y : I → V → V → ℝ := fun i =>
    if 0 < p i then factor (M i) else factor (M i0)
  have hY (i : I) : TwoFactor (Y i) := by
    dsimp [Y]
    split
    · exact hfactor i ‹0 < p i›
    · exact hfactor i0 hi0
  rw [mem_convexHull_iff_exists_fintype]
  refine ⟨I, hI, p, Y, hp, hsum, hY, ?_⟩
  funext a b
  have hterm (i : I) : p i * Y i a b = p i * factor (M i) a b := by
    by_cases hi : 0 < p i
    · simp [Y, hi]
    · have hpi : p i = 0 := le_antisymm (not_lt.mp hi) (hp i)
      simp [hpi]
  simp only [sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [hterm]
  by_cases hab : a = b
  · subst b
    simp [factor, hx.diag_zero]
  · simp_rw [factor, if_neg hab]
    have hsplit (i : I) :
        p i * (1 - M i (a, some b) (b, some a) / 2) =
          p i - (p i * M i (a, some b) (b, some a)) / 2 := by
      ring
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsum]
    have hcross := hvalue (port a b) (port b a)
    rw [lift_reverse_ports hx hab] at hcross
    change (∑ i, p i * M i (a, some b) (b, some a)) = 2 - 2 * x a b at hcross
    rw [hcross]
    ring

#print axioms twoFactor_mixture

end
end FactorGadget
