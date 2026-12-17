import CountFilter
import ShiftMass

/-!
# A lower bound from partial assignments

At each node the residual can be negative only at a cost in the remaining count.
A polynomial in that count combines the positive branches. Each step adds a known error.
This argument uses only truncated moments.
-/

namespace DirectedGap
open Finset Localizing

variable {E : Type} [DecidableEq E] [Fintype E]

/-- After at most `H` positive shifts, a lower bound holds with no penalty.
Each bound before that step can use the sum of the unselected variables in `T`. -/
theorem count_descent {R H m : ℕ} {n c : ℝ} (hn : 0 < n) (hc : 0 ≤ c)
    (T : Finset E) (A M : Finset E → ℝ) (hM : PSD R M)
    (hAeq : FixedMass (2*R) n A) (hMeq : FixedMass (2*R) n M)
    (hleaf : ∀ S ⊆ T, H ≤ S.card → ∀ d, d + S.card ≤ R →
      PSD d (fun U => A (S ∪ U)))
    (hfloor : ∀ S ⊆ T, ∀ d, d + S.card ≤ R →
      PSD d ((fun U => A (S ∪ U)) +
        c • countOp (T \ S) n⁻¹ (fun U => M (S ∪ U))))
    (hbudget : H*(m+2) ≤ R) :
    PSD (R - H*(m+2)) (A + ((H:ℝ) * (c / (2*(m:ℝ)+1)^2)) • M) := by
  let err := c / (2*(m:ℝ)+1)^2
  have he : 0 ≤ err := by unfold err; positivity
  have step (k : ℕ) (S : Finset E) (hs : S ⊆ T) (hk : H ≤ S.card+k)
      (r : ℕ) (hr : r + S.card + k*(m+2) ≤ R) :
      PSD r ((fun U => A (S ∪ U)) + ((k:ℝ) * err) • (fun U => M (S ∪ U))) := by
    induction k generalizing S r with
    | zero =>
      simpa using hleaf S hs (by omega) r (by omega)
    | succ k ih =>
      rw [Nat.succ_mul] at hr
      let Y := fun U => M (S ∪ U)
      let B := (fun U => A (S ∪ U)) + ((k:ℝ) * err) • Y
      let D := T \ S
      let z := countOp D n⁻¹
      have hy : PSD (r+m+1) Y :=
        psd_union S (psd_mono (by omega) hM)
      have hym : FixedMass (2*(r+m)+1) n Y :=
        hMeq.condition S (by omega)
      have hbm : FixedMass (2*(r+m)+1) n B :=
        (hAeq.condition S (by omega)).add_smul hym _
      have hz : PSD (r+m+1) (z B) := by
        refine psd_count_of_shifts (inv_nonneg.mpr hn.le) ?_
        intro e heD
        obtain ⟨het,hes⟩ := mem_sdiff.mp heD
        have hcard := card_insert_of_not_mem hes
        have h := ih (insert e S) (insert_subset_iff.mpr ⟨het,hs⟩) (by omega)
          (r+m+1) (by omega)
        simpa only [B,Y,Pi.add_apply,Pi.smul_apply,insert_union,union_insert] using h
      have hb : PSD (r+m) (B + c • z Y) := by
        have h := hfloor S hs (r+m) (by omega)
        intro I _ U w hU
        have h1 : 0 ≤ quad U w ((fun W => A (S ∪ W)) + c • z Y) := h I U w hU
        have h2 : 0 ≤ quad U w Y := hy I U w fun i => Nat.le_succ_of_le (hU i)
        change 0 ≤ quad U w (B + c • z Y)
        simp only [B,map_add,map_smul,smul_eq_mul] at h1 ⊢
        linarith only [h1,mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) he) h2]
      have hfy := psd_count_complement D hn hy (hMeq.condition S (by omega))
      have hfz := psd_count_complement D hn hz (hbm.count D n⁻¹)
      have hzz : PSD (r+m) (z (z B)) :=
        psd_count_of_shifts (inv_nonneg.mpr hn.le) fun e _ => psd_insert hz e
      have hf := count_filter (r := r) (m := m) D n⁻¹ c hc B Y hb hfy hzz hfz
      change PSD r (B + err • Y) at hf
      rw [Nat.cast_succ,add_mul,one_mul,add_smul,← add_assoc]
      exact hf
  simpa [err] using step H ∅ (empty_subset T) (by simp) (R - H*(m+2)) (by simp; omega)

#print axioms count_descent

end DirectedGap
