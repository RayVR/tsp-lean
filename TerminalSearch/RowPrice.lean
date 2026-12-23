import Prescribed.PaidWalks

/-!
# Mean prices and vertex charges for one list of walks
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

private theorem frequency_use {E : Type} [Fintype E] [DecidableEq E]
    {k q : ℕ} {p : E → ℕ} {X : Fin (k * q) → Finset E} {R : Finset E}
    (hf : ∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * p e) (e : E) :
    Use (fun _ => 1) X e + 2 * Use (fun _ => 1) (fun i => R \ X i) e =
      (q : ℝ) *
        (if e ∈ R then 2 * (k : ℝ) - (p e : ℝ) else (p e : ℝ)) := by
  have hx : Use (fun _ => 1) X e = (q : ℝ) * (p e : ℝ) := by
    simpa only [Use, Nat.cast_sum, Nat.cast_mul, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero] using congrArg (fun n : ℕ => (n : ℝ)) (hf e)
  by_cases heR : e ∈ R
  · have hall : Use (fun _ => 1) X e + Use (fun _ => 1) (fun i => R \ X i) e =
        ((k * q : ℕ) : ℝ) := by
      unfold Use
      rw [← sum_add_distrib]
      have hterm (i : Fin (k * q)) :
          (if e ∈ X i then (1 : ℝ) else 0) +
            (if e ∈ R \ X i then 1 else 0) = 1 := by
        by_cases heX : e ∈ X i <;> simp [heR, heX]
      rw [sum_congr rfl fun i _ => hterm i]
      simp
    simp only [heR, if_true, hx] at hall ⊢
    push_cast at hall
    linarith
  · rw [if_neg heR, hx]
    simp [Use, heR]

/-- The edge frequencies give the exact mean row price. -/
theorem frequency_price_sum {E : Type} [Fintype E] [DecidableEq E]
    {k q : ℕ} {p : E → ℕ} {X : Fin (k * q) → Finset E} {R : Finset E}
    (hf : ∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * p e)
    (w : E → ℝ) :
    (∑ i, ((∑ e ∈ X i, w e) + 2 * ∑ e ∈ R \ X i, w e)) =
      (q : ℝ) * ∑ e,
        (if e ∈ R then 2 * (k : ℝ) - (p e : ℝ) else (p e : ℝ)) * w e := by
  have hprice (A : Fin (k * q) → Finset E) :
      (∑ i, ∑ e ∈ A i, w e) = ∑ e, Use (fun _ => 1) A e * w e := by
    rw [use_price]
    simp
  rw [sum_add_distrib, ← mul_sum, hprice X, hprice (fun i => R \ X i),
    mul_sum, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro e _
  rw [← mul_assoc, ← add_mul, frequency_use hf e]
  ring

/-- Exact frequencies and local charges give one paid walk. -/
theorem paid_of_frequency_rows {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {g : E → V × V}
    {k q : ℕ} {p : E → ℕ} {X : Fin (k * q) → Finset E} {R : Finset E}
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hk : 0 < k) (hq : 0 < q)
    (hf : ∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * p e)
    (he : ∀ i, EvenState g (X i))
    (hc : ∀ i, Connected g (X i ∪ R))
    (hp : ∀ v, (∑ i, portCharge (X i ∩ star g v).card) ≤ k * q)
    (w : E → ℝ) :
    PaidWalks g w
      (2 * (∑ e, w e) - (3 / (k : ℝ)) * ∑ e,
        (if e ∈ R then 2 * (k : ℝ) - (p e : ℝ) else (p e : ℝ)) * w e) := by
  intro s hn
  letI : Nonempty (Fin (k * q)) := ⟨⟨0, Nat.mul_pos hk hq⟩⟩
  let C := ∑ e,
    (if e ∈ R then 2 * (k : ℝ) - (p e : ℝ) else (p e : ℝ)) * w e
  have hrows :
      (∑ i, ((∑ e ∈ X i, w e) + 2 * ∑ e ∈ R \ X i, w e)) =
        (q : ℝ) * C := frequency_price_sum hf w
  have hports :
      (∑ i, ∑ v, s v * (portCharge (X i ∩ star g v).card : ℝ)) ≤
        ∑ _i : Fin (k * q), ∑ v, s v := by
    rw [sum_comm]
    calc
      _ ≤ ∑ v, s v * (k * q : ℕ) := by
        apply sum_le_sum
        intro v _
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (hn v)
        exact_mod_cast hp v
      _ = ∑ _i : Fin (k * q), ∑ v, s v := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_mul]
        ring
  have hkreal : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hk)
  have hcost :
      (∑ i, (3 * ((∑ e ∈ X i, w e) + 2 * ∑ e ∈ R \ X i, w e) +
        (2 * (∑ e, w e) - (3 / (k : ℝ)) * C))) =
        ∑ _i : Fin (k * q), 2 * (∑ e, w e) := by
    rw [sum_add_distrib, ← mul_sum, hrows, sum_const, sum_const, card_univ,
      Fintype.card_fin]
    simp only [nsmul_eq_mul, Nat.cast_mul]
    field_simp
    ring
  have havg :
      (∑ i, (3 * ((∑ e ∈ X i, w e) + 2 * ∑ e ∈ R \ X i, w e) +
        (2 * (∑ e, w e) - (3 / (k : ℝ)) * C) +
        ∑ v, s v * (portCharge (X i ∩ star g v).card : ℝ))) ≤
        ∑ _i : Fin (k * q), (2 * (∑ e, w e) + ∑ v, s v) := by
    calc
      _ = (∑ i, (3 * ((∑ e ∈ X i, w e) + 2 * ∑ e ∈ R \ X i, w e) +
          (2 * (∑ e, w e) - (3 / (k : ℝ)) * C))) +
          ∑ i, ∑ v, s v * (portCharge (X i ∩ star g v).card : ℝ) :=
        sum_add_distrib
      _ ≤ (∑ _i : Fin (k * q), 2 * (∑ e, w e)) +
          ∑ _i : Fin (k * q), ∑ v, s v := add_le_add hcost.le hports
      _ = _ := sum_add_distrib.symm
  obtain ⟨i, _, hi⟩ := exists_le_of_sum_le univ_nonempty havg
  refine ⟨X i, R \ X i, fun e _ => hl e, he i, ?_, hi⟩
  simpa only [union_sdiff_self_eq_union] using hc i

private theorem tier_weight_sum {E : Type} [Fintype E] [DecidableEq E]
    {A R : Finset E} (hr : R ⊆ A) (w : E → ℝ) :
    (∑ e, (if e ∈ R then 2 * (3 : ℝ) - ((if e ∈ A then 2 else 1 : ℕ) : ℝ)
      else ((if e ∈ A then 2 else 1 : ℕ) : ℝ)) * w e) =
      (∑ e, w e) + ((∑ e ∈ A, w e) + 2 * ∑ e ∈ R, w e) := by
  have hsum (B : Finset E) :
      (∑ e ∈ B, w e) = ∑ e, if e ∈ B then w e else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [hsum A, hsum R, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases heR : e ∈ R
  · have heA := hr heR
    simp [heR, heA]
    ring
  · by_cases heA : e ∈ A
    · simp [heR, heA]
      ring
    · simp [heR, heA]

/-- The two-tier frequencies give the original row-price identity. -/
theorem tier_price_sum {E : Type} [Fintype E] [DecidableEq E]
    {q : ℕ} {X : Fin (3 * q) → Finset E} {A R : Finset E}
    (hr : R ⊆ A)
    (hf : ∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * (if e ∈ A then 2 else 1))
    (w : E → ℝ) :
    (∑ i, ((∑ e ∈ X i, w e) + 2 * ∑ e ∈ R \ X i, w e)) =
      (q : ℝ) * ((∑ e, w e) + ((∑ e ∈ A, w e) + 2 * ∑ e ∈ R, w e)) := by
  rw [frequency_price_sum hf w]
  congr 1
  simpa only [Nat.cast_ofNat] using tier_weight_sum hr w

/-- The two-tier frequencies give the original paid-walk result. -/
theorem paid_of_tier_rows {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {g : E → V × V}
    {q : ℕ} {X : Fin (3 * q) → Finset E} {A R : Finset E}
    (hl : ∀ e, (g e).1 ≠ (g e).2) (hq : 0 < q) (hr : R ⊆ A)
    (hf : ∀ e, (∑ i, if e ∈ X i then 1 else 0) = q * (if e ∈ A then 2 else 1))
    (he : ∀ i, EvenState g (X i))
    (hc : ∀ i, Connected g (X i ∪ R))
    (hp : ∀ v, (∑ i, portCharge (X i ∩ star g v).card) ≤ 3 * q)
    (w : E → ℝ) :
    PaidWalks g w
      ((∑ e, w e) - ((∑ e ∈ A, w e) + 2 * ∑ e ∈ R, w e)) := by
  have h := paid_of_frequency_rows hl (k := 3) (by decide) hq hf he hc hp w
  convert h using 1
  rw [show (∑ e,
      (if e ∈ R then 2 * ((3 : ℕ) : ℝ) - ((if e ∈ A then 2 else 1 : ℕ) : ℝ)
      else ((if e ∈ A then 2 else 1 : ℕ) : ℝ)) * w e) =
      (∑ e, w e) + ((∑ e ∈ A, w e) + 2 * ∑ e ∈ R, w e) by
        simpa only [Nat.cast_ofNat] using tier_weight_sum hr w]
  norm_num
  ring

#print axioms frequency_price_sum
#print axioms paid_of_frequency_rows
#print axioms tier_price_sum
#print axioms paid_of_tier_rows

end
end RailBridge.Paired
