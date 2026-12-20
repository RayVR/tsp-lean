import IntegralLoads

/-!
# Signed price tests with integer loads

One witness for each signed price gives one list of witnesses with equal weights and exact loads.
Two copies of each constraint replace each equality with two upper bounds.
-/

namespace RailBridge

open Finset

/-- One witness for each signed price gives one list of witnesses with exact integer loads. -/
theorem signed_load {E J : Type} [Fintype E] [Fintype J] [DecidableEq E]
    (d : ℕ) (hd : 0 < d) (L : J → E → ℕ) (b : E → ℕ)
    (hc : ∀ w : E → ℝ,
      ∃ j, (∑ e, (L j e : ℝ) * w e) ≤ ∑ e, (b e : ℝ) / d * w e) :
    ∃ q : ℕ, 0 < q ∧ ∃ f : Fin (d * q) → J, ∀ e, (∑ i, L (f i) e) = q * b e := by
  let K : ℕ := (∑ e, b e) + ∑ j, ∑ e, L j e
  have hL : ∀ j e, L j e ≤ K := fun j e =>
    le_trans (le_trans (single_le_sum (f := L j) (fun _ _ => Nat.zero_le _) (mem_univ e))
      (single_le_sum (f := fun j => ∑ e, L j e) (fun _ _ => Nat.zero_le _) (mem_univ j)))
      (Nat.le_add_left _ _)
  have hb : ∀ e, b e ≤ d * K := fun e =>
    le_trans (le_trans (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ e))
      (Nat.le_add_right _ _)) (Nat.le_mul_of_pos_left K hd)
  let L' : J → E × Bool → ℕ := fun j p => cond p.2 (L j p.1) (K - L j p.1)
  let b' : E × Bool → ℕ := fun p => cond p.2 (b p.1) (d * K - b p.1)
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  obtain ⟨q, hq, f, hf⟩ := uniform_load d hd L' b' (by
    intro w _
    obtain ⟨j, hj⟩ := hc (fun e => w (e, true) - w (e, false))
    refine ⟨j, ?_⟩
    have h1 : (∑ p : E × Bool, (L' j p : ℝ) * w p) =
        (∑ e, (L j e : ℝ) * (w (e, true) - w (e, false))) + ∑ e, (K : ℝ) * w (e, false) := by
      rw [Fintype.sum_prod_type, ← sum_add_distrib]
      refine sum_congr rfl fun e _ => ?_
      rw [Fintype.sum_bool]
      simp only [L', cond_true, cond_false, Nat.cast_sub (hL j e)]
      ring
    have h2 : (∑ p : E × Bool, (b' p : ℝ) / d * w p) =
        (∑ e, (b e : ℝ) / d * (w (e, true) - w (e, false))) + ∑ e, (K : ℝ) * w (e, false) := by
      rw [Fintype.sum_prod_type, ← sum_add_distrib]
      refine sum_congr rfl fun e _ => ?_
      rw [Fintype.sum_bool]
      simp only [b', cond_true, cond_false, Nat.cast_sub (hb e), Nat.cast_mul]
      field_simp [hd0]
      ring
    linarith)
  refine ⟨q, hq, f, fun e => ?_⟩
  have hle : (∑ i, L (f i) e) ≤ q * b e := hf (e, true)
  have hge : (∑ i, (K - L (f i) e)) ≤ q * (d * K - b e) := hf (e, false)
  have hsumL : (∑ i, (K - L (f i) e)) + (∑ i, L (f i) e) = d * q * K := by
    rw [← sum_add_distrib]
    trans ∑ _ : Fin (d * q), K
    · refine sum_congr rfl fun i _ => Nat.sub_add_cancel (hL (f i) e)
    · simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hsumb : q * (d * K - b e) + q * b e = d * q * K := by
    rw [← mul_add, Nat.sub_add_cancel (hb e)]
    ring
  omega

#print axioms signed_load

end RailBridge
