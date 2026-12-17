import Crown

/-!
# Crown count bound

The count sum plus the residual `R` is not less than `target k` when `2 ≤ k`, `4 * k ≤ e`, and `2 * k ≤ c`.
-/

namespace Crown
open Finset

/-- When `4 * k + 1 ≤ e`, the count sum plus `R` is not less than `target k`. -/
private lemma count_bound_large_e {k e c : ℕ} (hk : 2 ≤ k)
    (he : 4 * k + 1 ≤ e) (hc : 2 * k ≤ c) {R : ℝ} (hr : 0 ≤ R) :
    target k ≤ (2 * (k : ℝ) - 2) * e + (2 * (k : ℝ) - 3) * c + R := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have heR : 4 * (k : ℝ) + 1 ≤ (e : ℝ) := by exact_mod_cast he
  have hcR : 2 * (k : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have h1 : (2 * (k : ℝ) - 2) * (4 * (k : ℝ) + 1) ≤ (2 * (k : ℝ) - 2) * (e : ℝ) :=
    mul_le_mul_of_nonneg_left heR (by linarith)
  have h2 : (2 * (k : ℝ) - 3) * (2 * (k : ℝ)) ≤ (2 * (k : ℝ) - 3) * (c : ℝ) :=
    mul_le_mul_of_nonneg_left hcR (by linarith)
  unfold target
  nlinarith

/-- When `2 * k + 2 ≤ c`, the count sum plus `R` is not less than `target k`. -/
private lemma count_bound_large_c {k e c : ℕ} (hk : 2 ≤ k)
    (he : 4 * k ≤ e) (hc : 2 * k + 2 ≤ c) {R : ℝ} (hr : 0 ≤ R) :
    target k ≤ (2 * (k : ℝ) - 2) * e + (2 * (k : ℝ) - 3) * c + R := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have heR : 4 * (k : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
  have hcR : 2 * (k : ℝ) + 2 ≤ (c : ℝ) := by exact_mod_cast hc
  have h1 : (2 * (k : ℝ) - 2) * (4 * (k : ℝ)) ≤ (2 * (k : ℝ) - 2) * (e : ℝ) :=
    mul_le_mul_of_nonneg_left heR (by linarith)
  have h2 : (2 * (k : ℝ) - 3) * (2 * (k : ℝ) + 2) ≤ (2 * (k : ℝ) - 3) * (c : ℝ) :=
    mul_le_mul_of_nonneg_left hcR (by linarith)
  unfold target
  nlinarith

/-- When `e = 4 * k`, `c = 2 * k + 1`, and `0 ≤ R`, the value `R` is not less than `1`. -/
private lemma rest_ge_one_of_odd {k e c : ℕ} (he : e = 4 * k) (hc : c = 2 * k + 1)
    (q : Fin (2 * k) → ℕ) (R : ℝ) (hr : 0 ≤ R)
    (hs : R = 2 * (∑ i, (q i : ℝ)) - 2 * (k : ℝ) * ((e : ℝ) - c) - c) :
    1 ≤ R := by
  have heR : (e : ℝ) = 4 * (k : ℝ) := by exact_mod_cast he
  have hcR : (c : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hc
  rw [heR, hcR] at hs
  have hsum : (∑ i, (q i : ℝ)) = ((∑ i, q i : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
  have hleR : ((2 * (2 * k * k) + 1 : ℕ) : ℝ) ≤ ((2 * ∑ i, q i : ℕ) : ℝ) := by
    push_cast
    linarith [hr, hs, hsum]
  have hleN : 2 * (2 * k * k) + 1 ≤ 2 * ∑ i, q i := by
    exact_mod_cast hleR
  have hqN : 2 * k * k + 1 ≤ ∑ i, q i := by
    omega
  have hqR : 2 * (k : ℝ) * (k : ℝ) + 1 ≤ ∑ i, (q i : ℝ) := by
    rw [hsum]
    exact_mod_cast hqN
  linarith [hs, hqR]

/-- Each value of `q` is not less than `k`, and each pair sum is not less than `2 * k + 1`.
Then the sum of `q` is not less than `2 * k * (k + 1) - 1`. -/
private lemma sum_ge_of_pair_bounds {k : ℕ} (hk : 2 ≤ k) (q : Fin (2 * k) → ℕ)
    (hd : ∀ i, k ≤ q i)
    (hp : ∀ i j, i ≠ j → 2 * k + 1 ≤ q i + q j) :
    2 * (k : ℝ) * ((k : ℝ) + 1) - 1 ≤ ∑ i, (q i : ℝ) := by
  have hne : (univ : Finset (Fin (2 * k))).Nonempty :=
    ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨t, -, htmin⟩ := exists_min_image (univ : Finset (Fin (2 * k))) q hne
  have hother : ∀ i ∈ univ.erase t, (k : ℝ) + 1 ≤ (q i : ℝ) := by
    intro i hi
    have hne_it : i ≠ t := (mem_erase.mp hi).1
    have hmin : q t ≤ q i := htmin i (mem_univ i)
    have hpair : 2 * k + 1 ≤ q i + q t := hp i t hne_it
    have hqi : k + 1 ≤ q i := by omega
    exact_mod_cast hqi
  have ht : (k : ℝ) ≤ (q t : ℝ) := by
    exact_mod_cast hd t
  have hsplit : (∑ i : Fin (2 * k), (q i : ℝ)) =
      (q t : ℝ) + ∑ i ∈ univ.erase t, (q i : ℝ) := by
    rw [add_sum_erase univ (fun i => (q i : ℝ)) (mem_univ t)]
  have herase : ∑ i ∈ univ.erase t, ((k : ℝ) + 1) ≤ ∑ i ∈ univ.erase t, (q i : ℝ) :=
    sum_le_sum hother
  have hcardN : (univ.erase t).card + 1 = 2 * k := by
    have h1 : (univ.erase t).card = (univ : Finset (Fin (2 * k))).card - 1 :=
      card_erase_of_mem (mem_univ t)
    have h2 : (univ : Finset (Fin (2 * k))).card = 2 * k := by simp
    omega
  have hcardR : ((univ.erase t).card : ℝ) = 2 * (k : ℝ) - 1 := by
    have hcast : ((univ.erase t).card : ℝ) + 1 = 2 * (k : ℝ) := by
      exact_mod_cast hcardN
    linarith
  have hconst : ∑ _i ∈ univ.erase t, ((k : ℝ) + 1) = (2 * (k : ℝ) - 1) * ((k : ℝ) + 1) := by
    rw [sum_const, nsmul_eq_mul, hcardR]
  nlinarith [hsplit, herase, hconst, ht]

/-- The count sum plus the residual `R` is not less than `target k`. -/
theorem count_bound {k e c : ℕ} (hk : 2 ≤ k) (he : 4*k ≤ e) (hc : 2*k ≤ c)
    (q : Fin (2*k) → ℕ) (R : ℝ) (hr : 0 ≤ R)
    (hs : R = 2 * (∑ i, (q i : ℝ)) - 2 * (k : ℝ) * ((e : ℝ) - c) - c)
    (hd : ∀ i, (e : ℝ) - c ≤ 2 * (q i : ℝ))
    (hp : ∀ i j, i ≠ j → 2 + 2 * ((e : ℝ) - c) ≤ 2 * (q i : ℝ) + 2 * q j) :
    target k ≤ (2*(k : ℝ)-2) * e + (2*(k : ℝ)-3) * c + R := by
  by_cases he1 : 4 * k + 1 ≤ e
  · exact count_bound_large_e hk he1 hc hr
  · by_cases hc2 : 2 * k + 2 ≤ c
    · exact count_bound_large_c hk he hc2 hr
    · have he0 : e = 4 * k := by omega
      have heR : (e : ℝ) = 4 * (k : ℝ) := by exact_mod_cast he0
      by_cases hc1 : c = 2 * k + 1
      · have hR1 : 1 ≤ R := rest_ge_one_of_odd he0 hc1 q R hr hs
        have hcR : (c : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hc1
        unfold target
        nlinarith [heR, hcR, hR1]
      · have hc0 : c = 2 * k := by omega
        have hcR : (c : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hc0
        have hdN : ∀ i, k ≤ q i := by
          intro i
          have hdi : (k : ℝ) ≤ (q i : ℝ) := by linarith [hd i, heR, hcR]
          exact_mod_cast hdi
        have hpN : ∀ i j, i ≠ j → 2 * k + 1 ≤ q i + q j := by
          intro i j hij
          have hpi : ((2 * k + 1 : ℕ) : ℝ) ≤ ((q i + q j : ℕ) : ℝ) := by
            push_cast
            linarith [hp i j hij, heR, hcR]
          exact_mod_cast hpi
        have hsum := sum_ge_of_pair_bounds hk q hdN hpN
        have hR : 2 * (k : ℝ) - 2 ≤ R := by
          nlinarith [hs, heR, hcR, hsum]
        unfold target
        nlinarith [heR, hcR, hR]

#print axioms count_bound

end Crown
