import JointRankLaw
import RationalCone

/-!
# Finite price tests with integer loads

One witness for each nonnegative price gives one list of witnesses with equal weights.
The finite system determines the common denominator.
-/

namespace RailBridge

open Finset Matrix

variable {E J : Type} [Fintype E] [Fintype J]

private theorem rational_load (L : J → E → ℕ) (b : E → ℚ)
    (z : J → ℝ) (hz : ∀ j, 0 ≤ z j) (hs : ∑ j, z j = 1)
    (hu : ∀ e, (∑ j, z j * L j e) ≤ (b e : ℝ)) :
    ∃ p : J → ℚ, (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧
      ∀ e, (∑ j, p j * L j e) ≤ b e := by
  classical
  let M : Matrix Unit J ℚ := fun _ _ => 1
  let A : Matrix (J ⊕ E) J ℚ :=
    fun r j => Sum.elim (fun i => if j = i then -1 else 0) (fun e => (L j e : ℚ)) r
  let rhs : J ⊕ E → ℚ := Sum.elim (fun _ => 0) b
  obtain ⟨p, hp, h⟩ := RationalCone.exists_rat_mulVec_eq_and_le M (fun _ => 1) A rhs (by
    refine ⟨z, ?_, ?_⟩
    · funext
      simp [mulVec, dotProduct, RationalOrbit.castMatrix, RationalOrbit.castVec, M, hs]
    rintro (i | e)
    · have hcast (j : J) : ((if j = i then -1 else 0 : ℚ) : ℝ) = if j = i then -1 else 0 := by
        split <;> norm_num
      simpa [mulVec, dotProduct, RationalOrbit.castMatrix, A, rhs, hcast, ite_mul]
        using hz i
    simpa [mulVec, dotProduct, RationalOrbit.castMatrix, A, rhs, mul_comm]
      using hu e)
  refine ⟨p, fun i => ?_, ?_, fun e => ?_⟩
  · simpa [mulVec, dotProduct, A, rhs, ite_mul] using h (.inl i)
  · simpa [mulVec, dotProduct, M] using congrFun hp ()
  simpa [mulVec, dotProduct, A, rhs, mul_comm] using h (.inr e)

/-- The number of rows is a positive multiple of the input denominator. -/
theorem uniform_load [DecidableEq E] (d : ℕ) (hd : 0 < d) (L : J → E → ℕ) (b : E → ℕ)
    (hc : ∀ w : E → ℝ, (∀ e, 0 ≤ w e) →
      ∃ j, (∑ e, (L j e : ℝ) * w e) ≤ ∑ e, (b e : ℝ) / d * w e) :
    ∃ q : ℕ, 0 < q ∧ ∃ f : Fin (d * q) → J, ∀ e, (∑ i, L (f i) e) ≤ q * b e := by
  obtain ⟨z,hz,hs,hu⟩ := load_distribution (b := fun e => (b e : ℝ) / d)
    (fun j e => (L j e : ℝ)) hc
  obtain ⟨p,hp,hp1,hL⟩ := rational_load L (fun e => (b e : ℚ) / d) z hz hs
    (by simpa only [Rat.cast_div, Rat.cast_natCast] using hu)
  let q := ∏ j, (p j).den
  have hq : 0 < q := prod_pos fun _ _ => Rat.den_pos _
  have hmul (j) : ∃ m : ℕ, (m : ℚ) = ↑(d * q) * p j := by
    obtain ⟨r,hr⟩ := dvd_mul_of_dvd_right
      (dvd_prod_of_mem (fun i => (p i).den) (mem_univ j)) d
    refine ⟨(p j).num.toNat * r, ?_⟩
    have he : ((p j).num.toNat : ℚ) = ((p j).num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hp j))
    rw [hr, Nat.cast_mul, Nat.cast_mul, he, ← Rat.mul_den_eq_num]
    ring
  choose m hm using hmul
  have hcard : ∑ j, m j = d * q := by
    apply Nat.cast_injective (R := ℚ)
    rw [Nat.cast_sum]
    simp_rw [hm]
    rw [← mul_sum, hp1, mul_one]
  let e : Fin (d * q) ≃ (Σ j, Fin (m j)) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_sigma, Fintype.card_fin, hcard])
  refine ⟨q,hq,fun i => (e i).1,fun u => ?_⟩
  rw [e.sum_comp (fun v => L v.1 u), Fintype.sum_sigma]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  apply Nat.cast_le (α := ℚ) |>.mp
  rw [Nat.cast_sum, Nat.cast_mul]
  simp_rw [Nat.cast_mul, hm, mul_assoc]
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (hL u) (by positivity)).trans (le_of_eq ?_)
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  push_cast
  field_simp
  ring

#print axioms uniform_load

/-- The number of rows can increase without a bound as the excess tends to zero. -/
theorem uniform_load_limit [DecidableEq E] (d : ℕ) (hd : 0 < d)
    (L : J → E → ℕ) (b : E → ℕ) (C : ℕ)
    (h : ∀ n : ℕ, 0 < n → ∃ q : ℕ, 0 < q ∧ ∃ f : Fin (d * q) → J,
      ∀ e, n * (∑ i, L (f i) e) ≤ q * (n * b e + C)) :
    ∃ q : ℕ, 0 < q ∧ ∃ f : Fin (d * q) → J, ∀ e, (∑ i, L (f i) e) ≤ q * b e := by
  apply uniform_load d hd L b
  intro w hw
  obtain ⟨q₀,hq₀,f₀,_⟩ := h 1 (by decide)
  haveI : Nonempty J := ⟨f₀ ⟨0, Nat.mul_pos hd hq₀⟩⟩
  let cost := fun j => ∑ e, (L j e : ℝ) * w e
  let B := ∑ e, (b e : ℝ) * w e
  let W := ∑ e, w e
  obtain ⟨j,_,hj⟩ := exists_min_image (univ : Finset J) cost univ_nonempty
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨j, ?_⟩
  have hdiv : (∑ e, (b e : ℝ) / d * w e) = B / d := by
    simp [B, sum_div, div_mul_eq_mul_div]
  rw [hdiv, le_div_iff₀ hd',mul_comm]
  change d * cost j ≤ B
  by_contra! hlt
  obtain ⟨n,hn⟩ := exists_nat_gt ((C : ℝ) * W / (d * cost j - B))
  have hg := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hn
  have hn' : 0 < n := by
    have hW : 0 ≤ W := sum_nonneg fun e _ => hw e
    apply Nat.cast_pos (α := ℝ) |>.mp
    exact lt_of_le_of_lt (div_nonneg (by positivity) (sub_pos.mpr hlt).le) hn
  obtain ⟨q,hq,f,hf⟩ := h n hn'
  have bound : (n : ℝ) * (∑ i, cost (f i)) ≤ q * (n * B + C * W) := by
    unfold cost B W
    rw [sum_comm, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
    apply sum_le_sum
    intro e _
    rw [← sum_mul, ← mul_assoc, ← mul_assoc, ← add_mul, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hw e)
    exact_mod_cast hf e
  have hlow : (d * q : ℝ) * cost j ≤ ∑ i, cost (f i) := by
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul] using
      (sum_le_sum (s := univ) fun i _ => hj (f i) (mem_univ _))
  have ha := (mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg n)).trans bound
  have hb := mul_lt_mul_of_pos_left hg (show (0 : ℝ) < q by exact_mod_cast hq)
  linarith only [ha,hb]

#print axioms uniform_load_limit

end RailBridge
