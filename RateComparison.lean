import PercolationRates

namespace RailBridge.Uniform

private def rateCheck (k d m : ℕ) : Bool :=
  if 2 ≤ k ∧ k ≤ 8 ∧ width k ≤ d ∧ d % 2 = 0 ∧ d ≤ 4*k ∧ 2 ≤ m ∧ m ≤ 6 ∧ (k = 2 → m = 2) then
    decide (compareBound k d m)
  else true

set_option maxHeartbeats 3500000 in
private theorem rate_grid :
    (List.range 9).all (fun k => (List.range 33).all fun d => (List.range 7).all fun m =>
       rateCheck k d m) = true := by
  decide +kernel

theorem rates_compare {k d m : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 8)
    (hd : width k ≤ d) (hde : Even d) (hd' : d ≤ 4*k)
    (hm : 2 ≤ m) (hm' : m ≤ 6) (h2 : k = 2 → m = 2) :
    compareBound k d m := by
  have g := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp rate_grid k (List.mem_range.mpr (by omega)))
      d (List.mem_range.mpr (by omega))) m (List.mem_range.mpr (by omega))
  have he := Nat.even_iff.mp hde
  unfold rateCheck at g
  rw [if_pos ⟨hk, hk', hd, he, hd', hm, hm', h2⟩] at g
  exact of_decide_eq_true g

#print axioms rates_compare

end RailBridge.Uniform

/-!
# Tail bounds for rates

Above `4k`, the rates stay constant and the ratio decreases at each even cut size.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

private lemma rate_eq_of_ge {k d m i : ℕ} (hi : i ≤ k) (hd : 4 * k ≤ d) (hm : 2 ≤ m) :
    rate k d m i = (i * m + 1) / 2 := by
  unfold rate
  have hmul : 2 * i ≤ i * m := by
    calc 2 * i = i * 2 := Nat.mul_comm 2 i
    _ ≤ i * m := Nat.mul_le_mul_left i hm
  exact max_eq_left (by omega)

private lemma rates_step {k d m : ℕ} (hd : 4 * k ≤ d) (hm : 2 ≤ m) :
    rates k (d + 2) m = rates k d m := by
  unfold rates
  apply List.map_congr_left
  intro j hj
  have hj' : j + 2 ≤ k := by
    have := List.mem_range.mp hj
    omega
  rw [rate_eq_of_ge hj' (by omega) hm, rate_eq_of_ge hj' hd hm]

private lemma compareBound_step {k d m : ℕ} (hk' : k ≤ 8) (hd : 4 * k ≤ d) (hm : 2 ≤ m)
    (h : compareBound k d m) : compareBound k (d + 2) m := by
  unfold compareBound at h ⊢
  rw [rates_step hd hm]
  set c : ℚ := ((1 : ℚ) - (k : ℚ) / 9) * (if m = 6 then 1 else 1 - (1 : ℚ) / 2 ^ (m - 1))
  have hc : 0 ≤ c := by
    apply mul_nonneg
    · have : (k : ℚ) ≤ 8 := by exact_mod_cast hk'
      linarith
    · split_ifs
      · norm_num
      · have hpow : (1 : ℚ) ≤ (2 : ℚ) ^ (m - 1) := one_le_pow₀ (by norm_num)
        have hdiv : (1 : ℚ) / (2 : ℚ) ^ (m - 1) ≤ 1 := (div_le_one (by positivity)).mpr hpow
        linarith
  have hpow_step : (2 : ℚ) ^ ((d + 2) / 6) / 2 ^ (d + 2) ≤
      (1 / 2 : ℚ) * ((2 : ℚ) ^ (d / 6) / 2 ^ d) := by
    have hnum : (2 : ℚ) ^ ((d + 2) / 6) ≤ (2 : ℚ) ^ (d / 6 + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hden : (2 : ℚ) ^ (d + 2) = 4 * (2 : ℚ) ^ d := by ring
    have hnum' : (2 : ℚ) ^ (d / 6 + 1) = 2 * (2 : ℚ) ^ (d / 6) := by ring
    rw [hden, div_le_iff₀ (by positivity)]
    have hrhs : (1 / 2 : ℚ) * ((2 : ℚ) ^ (d / 6) / (2 : ℚ) ^ d) * (4 * (2 : ℚ) ^ d) =
        2 * (2 : ℚ) ^ (d / 6) := by
      field_simp
      ring
    linarith
  have hL : ∀ n, ((1 : ℚ) - (k : ℚ) / 9) * (2 : ℚ) ^ (n / 6) / 2 ^ n *
      (if m = 6 then 1 else 1 - (1 : ℚ) / 2 ^ (m - 1)) = c * ((2 : ℚ) ^ (n / 6) / 2 ^ n) := by
    intro n; dsimp [c]; ring
  rw [hL] at h ⊢
  have hR_nonneg : 0 ≤ (k : ℚ) / 30 * (10 / 13 : ℚ) ^ d * atQ (rates k d m) :=
    le_trans (mul_nonneg hc (by positivity)) h
  calc c * ((2 : ℚ) ^ ((d + 2) / 6) / 2 ^ (d + 2))
      ≤ c * ((1 / 2 : ℚ) * ((2 : ℚ) ^ (d / 6) / 2 ^ d)) := mul_le_mul_of_nonneg_left hpow_step hc
    _ = (1 / 2 : ℚ) * (c * ((2 : ℚ) ^ (d / 6) / 2 ^ d)) := by ring
    _ ≤ (1 / 2 : ℚ) * ((k : ℚ) / 30 * (10 / 13 : ℚ) ^ d * atQ (rates k d m)) := by linarith
    _ ≤ (10 / 13 : ℚ) ^ 2 * ((k : ℚ) / 30 * (10 / 13 : ℚ) ^ d * atQ (rates k d m)) :=
        mul_le_mul_of_nonneg_right (by norm_num) hR_nonneg
    _ = (k : ℚ) / 30 * (10 / 13 : ℚ) ^ (d + 2) * atQ (rates k d m) := by ring

theorem rates_unbounded {k d m : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 8)
    (hd : width k ≤ d) (hde : Even d)
    (hm : 2 ≤ m) (hm' : m ≤ 6) (h2 : k = 2 → m = 2) :
    compareBound k d m := by
  by_cases hle : d ≤ 4 * k
  · exact rates_compare hk hk' hd hde hle hm hm' h2
  · obtain ⟨r, rfl⟩ := hde
    have hbase : compareBound k (4 * k) m := by
      have hw : width k ≤ 4 * k := by unfold width; split_ifs <;> omega
      exact rates_compare hk hk' hw ⟨2 * k, by ring⟩ le_rfl hm hm' h2
    have hstep : ∀ t : ℕ, compareBound k (4 * k + 2 * t) m := by
      intro t
      induction t with
      | zero => simpa using hbase
      | succ t ih =>
        have heq : 4 * k + 2 * (t + 1) = (4 * k + 2 * t) + 2 := by ring
        rw [heq]
        exact compareBound_step hk' (by omega) hm ih
    have hr : r + r = 4 * k + 2 * (r - 2 * k) := by omega
    rw [hr]
    exact hstep (r - 2 * k)

theorem singleton_rate {d : ℕ} (hd : 6 ≤ d) :
    (1 - (1 : ℝ)/9) * (2^(d/6) / 2^d) ≤ (1:ℝ)/30 * (10/13:ℝ)^d + 1/45 := by
  rcases eq_or_lt_of_le hd with rfl | h7
  · norm_num
  · have hexp : d / 6 + 6 ≤ d := by omega
    have hpow : (2 : ℝ) ^ (d / 6 + 6) ≤ (2 : ℝ) ^ d :=
      pow_le_pow_right₀ (by norm_num) hexp
    have hfrac : (2 : ℝ) ^ (d / 6) / (2 : ℝ) ^ d ≤ 1 / 64 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h64 : (2 : ℝ) ^ (d / 6) * 64 = (2 : ℝ) ^ (d / 6 + 6) := by
        rw [pow_add]
        norm_num
      linarith
    have hterm : 0 ≤ (1 : ℝ) / 30 * (10 / 13 : ℝ) ^ d := by positivity
    linarith

#print axioms rates_unbounded
#print axioms singleton_rate

end
end RailBridge.Uniform

/-!
# Real rate bound

The rational calculation gives a comparison of real probabilities.
-/

namespace RailBridge.Uniform
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U A : Finset V} {w : Finset E → ℝ}

theorem rate_cast {k d m : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 8)
    (hd : width k ≤ d) (hde : Even d)
    (hm : 2 ≤ m) (hm' : m ≤ 6) (h2 : k = 2 → m = 2)
    {x y : ℝ}
    (hx : x ≤ (if m = 6 then 1 else 1 - (1:ℝ) / 2^(m-1)) * (2^(d / 6) / 2^d))
    (hy : (10/13:ℝ)^d * curve (rates k d m) (10/13) ≤ y) :
    (1 - (k:ℝ)/9) * x ≤ (k:ℝ)/30 * y := by
  have hreal : (1 - (k : ℝ) / 9) *
      ((if m = 6 then 1 else 1 - (1 : ℝ) / 2 ^ (m - 1)) * (2 ^ (d / 6) / 2 ^ d)) ≤
      (k : ℝ) / 30 * ((10 / 13 : ℝ) ^ d * curve (rates k d m) (10 / 13)) := by
    have hcast := Rat.cast_le (K := ℝ).mpr (rates_unbounded hk hk' hd hde hm hm' h2)
    rw [← atQ_eq (rates k d m)]
    split_ifs at hcast ⊢ <;> push_cast at hcast <;>
      exact le_of_eq_of_le (by ring) (le_of_le_of_eq hcast (by ring))
  have hk_nonneg : 0 ≤ 1 - (k : ℝ) / 9 := by
    have : (k : ℝ) ≤ 8 := by exact_mod_cast hk'
    linarith
  calc (1 - (k : ℝ) / 9) * x
      ≤ (1 - (k : ℝ) / 9) *
          ((if m = 6 then 1 else 1 - (1 : ℝ) / 2 ^ (m - 1)) * (2 ^ (d / 6) / 2 ^ d)) :=
        mul_le_mul_of_nonneg_left hx hk_nonneg
    _ ≤ (k : ℝ) / 30 * ((10 / 13 : ℝ) ^ d * curve (rates k d m) (10 / 13)) := hreal
    _ ≤ (k : ℝ) / 30 * y := mul_le_mul_of_nonneg_left hy (by positivity)

end
end RailBridge.Uniform

#print axioms RailBridge.Uniform.rate_cast
