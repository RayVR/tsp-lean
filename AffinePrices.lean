import GreedyRows

/-!
# Cut prices that are affine on the sampled bases

Half-integral means give a gap of at least one half between a minimum
count and a strictly larger mean. A covariance bound for that gap suffices
for every affine price that is nonnegative on the bases.
-/

namespace CutLaw

open Finset

variable {I E S : Type} [Fintype I] [Fintype E] [DecidableEq E] [Fintype S]
    {p r : I → ℝ} {H : I → Finset E} {w : E → ℝ} {D : S → Finset E} {y : S → I → ℝ}

/-- Covariance of edge inclusion with an event that has submeasure r. -/
noncomputable def covariance (p r : I → ℝ) (H : I → Finset E) (e : E) : ℝ :=
  mass r H e - (∑ i, r i) * mass p H e

omit [Fintype E] in
private theorem excess_test (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (hx : ∀ e, mass p H e = 1/2) (hr : ∀ i, r i ≤ p i)
    {b : ℝ} (hc : ∀ A : Finset E, (∑ e ∈ A, covariance p r H e) ≤ (b - ∑ i, r i)/2)
    (A : Finset E) (k : ℕ) (hk : ∀ i, k ≤ crossings H A i) :
    (∑ e ∈ A, mass r H e) - (∑ i, r i) * k ≤ b * ((∑ e ∈ A, mass p H e) - k) := by
  have hgap : ∑ i, r i ≤ b := by
    have h := hc ∅
    rw [sum_empty] at h
    linarith
  have h₀ : (k : ℝ) ≤ ∑ e ∈ A, mass p H e := by
    rw [← crossings_mean]
    calc
      _ = ∑ i, p i * k := by rw [← sum_mul,h1,one_mul]
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by exact_mod_cast hk i) (hp i)
  rcases h₀.eq_or_lt with he|he
  · have hle := sum_le_sum (s := univ) fun i _ =>
      mul_le_mul_of_nonneg_right (hr i)
        (sub_nonneg.mpr (show (k : ℝ) ≤ crossings H A i by exact_mod_cast hk i))
    simp only [mul_sub,sum_sub_distrib,← sum_mul,crossings_mean,h1] at hle
    linarith only [hle,he,congrArg (fun x : ℝ => b*x) he]
  have hmean : (∑ e ∈ A, mass p H e) = A.card / (2:ℝ) := by simp [hx]; ring
  have hh : 2*k < A.card := by
    exact_mod_cast (show 2*(k:ℝ) < A.card by linarith only [hmean,he])
  have hd : (1:ℝ)/2 ≤ (∑ e ∈ A, mass p H e) - k := by
    have hnat : 2*(k:ℝ) + 1 ≤ A.card := by exact_mod_cast hh
    linarith only [hnat,hmean]
  have h := hc A
  simp only [covariance,sum_sub_distrib,← mul_sum] at h
  linarith only [h,mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hgap)]

/-- A bound on the sum of the positive covariances suffices. The
coefficients of the price may have either sign. -/
theorem affine_event (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (hx : ∀ e, mass p H e = 1/2) (hr : ∀ i, r i ≤ p i)
    (h : Matroid.ExchangeProperty (Set.range fun i => (H i : Set E)))
    {b : ℝ} (hc : ∀ A : Finset E, (∑ e ∈ A, covariance p r H e) ≤ (b - ∑ i, r i)/2)
    {z : I → ℝ} (hz : ∀ i, 0 ≤ z i)
    (ha : ∃ a : ℝ, ∃ v : E → ℝ, ∀ i, z i = a + ∑ e ∈ H i, v e) :
    (∑ i, r i * z i) ≤ b * ∑ i, p i * z i := by
  classical
  haveI : Nonempty I := by
    obtain ⟨i,_⟩ := nonempty_of_sum_ne_zero (h1.trans_ne one_ne_zero)
    exact ⟨i⟩
  let q (i : I) := r i - b * p i
  have hq : (∑ i, q i) = (∑ i, r i) - b := by simp [q,sum_sub_distrib,← mul_sum,h1]
  have hq₀ : ∑ i, q i ≤ 0 := by
    have ht := hc ∅
    rw [sum_empty] at ht
    linarith only [hq,ht]
  have he (e : E) : mass q H e = mass r H e - b * mass p H e := by
    unfold mass
    rw [mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases he : e ∈ H i <;> simp [q,he]
  obtain ⟨a,v,hv⟩ := ha
  have ht := affine_of_counts h hq₀ (by
    intro A k hk
    simp only [he,sum_sub_distrib,← mul_sum,hq]
    linarith only [excess_test hp h1 hx hr hc A k hk]) a v (fun i => (hz i).trans_eq (hv i))
  simp only [← hv, q,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum] at ht
  linarith only [ht]


/-- The law can use a different score for each tight cut. Each score
must dominate the odd event. The loose cuts have no price restriction. -/
theorem affine_prices (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (hx : ∀ e, mass p H e = 1/2)
    (h : Matroid.ExchangeProperty (Set.range fun i => (H i : Set E)))
    (hmin : ∀ s, (D s).card = 4 ∨ 6 ≤ (D s).card)
    (b : ℝ)
    (hs : ∀ s, (D s).card = 4 → ∃ r : I → ℝ, (∀ i, r i ≤ p i) ∧
      (∀ i, (if Odd (crossings H (D s) i) then p i else 0) ≤ r i) ∧
      ∀ A : Finset E, (∑ e ∈ A, covariance p r H e) ≤ (b - ∑ i, r i)/2)
    (hy : ∀ s i, 0 ≤ y s i)
    (ha : ∀ s, (D s).card = 4 →
      ∃ a : ℝ, ∃ v : E → ℝ, ∀ i, y s i = a + ∑ e ∈ H i, v e)
    (hpack : ∀ i e, (∑ s, if e ∈ D s then y s i else 0) ≤ w e) :
    (∑ i, p i * ((∑ e ∈ H i, w e) + ∑ s, if Odd (crossings H (D s) i) then y s i else 0)) +
      (∑ s, if (D s).card = 4 then (2/3-b) * (∑ i, p i * y s i) else 0) ≤
      2/3 * ∑ e, w e := by
  refine half_prices hp h1 hx hmin hy hpack (fun s => (2/3-b) * (∑ i, p i * y s i)) ?_
  intro s ht
  obtain ⟨r,hr,ho,hc⟩ := hs s ht
  have hl := affine_event hp h1 hx hr h hc (hy s) (ha s ht)
  have hu := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_right (ho i) (hy s i)
  simp only [ite_mul,zero_mul] at hu
  linarith only [hu.trans hl]

#print axioms affine_event
#print axioms affine_prices
end CutLaw
