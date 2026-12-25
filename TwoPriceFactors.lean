import PairRankPrices

/-!
# An exact product test for two complementary sets

At a given price use one of two fixed sets and double its cheapest
connectors. Failure always has a price table with at most two positive
values, one on each side. The test uses the two repair ranks separately.
-/

namespace RailBridge

open Finset

private theorem price_ratio {p q r s : ℕ}
    (h : (2*p - 6*r) * (2*q - 6*s) < p*q) :
    ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧
      (2*p - 6*(r : ℝ)) * x < q*y ∧ (2*q - 6*(s : ℝ)) * y < p*x := by
  let d := 2*p - 6*r
  let e := 2*q - 6*s
  have hq : (0 : ℝ) < q := by
    have hpos : 0 < p*q := lt_of_le_of_lt (Nat.zero_le _) h
    exact_mod_cast (Nat.pos_of_mul_pos_left hpos)
  have hd : 2*(p : ℝ) - 6*r ≤ d := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show 2*p ≤ d + 6*r by unfold d; omega)
  have he : 2*(q : ℝ) - 6*s ≤ e := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show 2*q ≤ e + 6*s by unfold e; omega)
  have hle : (d : ℝ)*e + 1 ≤ p*q := by exact_mod_cast (show d*e + 1 ≤ p*q from h)
  refine ⟨(e+1)*q,(e+1)*d+1,by positivity,by positivity,?_,?_⟩
  · apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hd (by positivity))
    linarith
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right he (by positivity))
  linarith [mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ e + 1)]

private theorem rank_product {p q r s : ℕ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : (2*(p : ℝ) - 6*r)*b < p*a) (h₂ : (2*(q : ℝ) - 6*s)*a < q*b)
    (hp : 0 < p) (hq : 0 < q) (h : p*q ≤ (2*p - 6*r) * (2*q - 6*s)) : False := by
  have hpos := lt_of_lt_of_le (Nat.mul_pos hp hq) h
  have hd : 6*r ≤ 2*p := by
    have := Nat.pos_of_mul_pos_right hpos
    omega
  have he : 6*s ≤ 2*q := by
    have := Nat.pos_of_mul_pos_left hpos
    omega
  have h' : (p : ℝ)*q ≤ (2*p - 6*(r : ℝ)) * (2*q - 6*(s : ℝ)) := by
    have h' := Nat.cast_le (α := ℝ) |>.mpr h
    simpa only [Nat.cast_mul,Nat.cast_sub hd,Nat.cast_sub he,Nat.cast_ofNat] using h'
  have hd' : (0 : ℝ) ≤ 2*(p : ℝ) - 6*r := sub_nonneg.mpr (by exact_mod_cast hd)
  have he' : (0 : ℝ) ≤ 2*(q : ℝ) - 6*s := sub_nonneg.mpr (by exact_mod_cast he)
  have hlt := (mul_le_mul_of_nonneg_left h₂.le (mul_nonneg hd' hb)).trans_lt
    (mul_lt_mul_of_pos_right h₁ ((mul_nonneg he' ha).trans_lt h₂))
  linarith [mul_le_mul_of_nonneg_right h' (mul_nonneg ha hb)]

variable {V E : Type} [Fintype E] [DecidableEq E] {g : E → V × V} {A : Finset E}

private theorem two_price_test (hall : Connected g univ)
    (h : ∀ w : E → ℝ, (∀ e, 0 ≤ w e) → ∃ S, (S = A ∨ S = Aᶜ) ∧
      (∑ e ∈ S, w e) + 2 * fee g w S ≤ 2/3 * ∑ e, w e)
    (P Q : Finset E) (hP : P ⊆ Aᶜ) (hQ : Q ⊆ A) :
    P.card * Q.card ≤ (2 * P.card - 6 * repairRank g A P) *
      (2 * Q.card - 6 * repairRank g Aᶜ Q) := by
  by_contra! hn
  obtain ⟨x,y,hx,hy,h₁,h₂⟩ := price_ratio hn
  let w (e) := (if e ∈ P then x else 0) + if e ∈ Q then y else 0
  have hw (e) : 0 ≤ w e := by unfold w; split_ifs <;> positivity
  have hA : ∑ e ∈ A, w e = Q.card * y := by
    have he (e) (he : e ∈ A) : w e = if e ∈ Q then y else 0 := by
      have hp : e ∉ P := fun h => mem_compl.mp (hP h) he
      simp [w,hp]
    rw [sum_congr rfl he,sum_ite_mem,inter_eq_right.mpr hQ,sum_const,nsmul_eq_mul]
  have hB : ∑ e ∈ Aᶜ, w e = P.card * x := by
    have he (e) (he : e ∈ Aᶜ) : w e = if e ∈ P then x else 0 := by
      have hq : e ∉ Q := fun h => mem_compl.mp he (hQ h)
      simp [w,hq]
    rw [sum_congr rfl he,sum_ite_mem,inter_eq_right.mpr hP,sum_const,nsmul_eq_mul]
  obtain ⟨S,hs,hc⟩ := h w hw
  rw [← sum_add_sum_compl A,hA,hB] at hc
  rcases hs with rfl | rfl
  · have hl := rank_cost_le hall S P w hw hx fun e he => by
      simp only [w,if_pos he]
      split <;> linarith
    linarith
  have hl := rank_cost_le hall Aᶜ Q w hw hy fun e he => by
    simp only [w,if_pos he]
    split <;> linarith
  linarith

variable [Fintype V] [DecidableEq V] [Nonempty V]

/-- The subtractions are in the natural numbers. If either factor vanishes
for two nonempty paid sets, the corresponding price test fails. -/
theorem two_price_factors (hall : Connected g univ) (ha : A.Nonempty) (hb : Aᶜ.Nonempty) :
    (∀ w : E → ℝ, (∀ e, 0 ≤ w e) → ∃ S, (S = A ∨ S = Aᶜ) ∧
      (∑ e ∈ S, w e) + 2 * fee g w S ≤ 2/3 * ∑ e, w e) ↔
    ∀ P ⊆ Aᶜ, ∀ Q ⊆ A, P.card * Q.card ≤ (2 * P.card - 6 * repairRank g A P) *
      (2 * Q.card - 6 * repairRank g Aᶜ Q) := by
  refine ⟨fun h P hp Q hq => two_price_test hall h P Q hp hq,?_⟩
  intro h w hw
  by_contra! hn
  obtain ⟨P,hP,h₁⟩ := rank_witness hall A hb w hw (hn A (.inl rfl))
  obtain ⟨Q,hQ,h₂⟩ := rank_witness hall Aᶜ (by simpa) w hw (hn Aᶜ (.inr rfl))
  rw [compl_compl] at hQ h₂
  have hp : 0 < P.card := by
    by_contra! hh
    have hz := card_eq_zero.mp (Nat.eq_zero_of_le_zero hh)
    have hr := repair_rank_le hall (connected_mono hall (show univ ⊆ A ∪ univ from subset_union_right)) P
    simp [hz] at hr
    simp [hz,hr] at h₁
  have hq : 0 < Q.card := by
    by_contra! hh
    have hz := card_eq_zero.mp (Nat.eq_zero_of_le_zero hh)
    have hr := repair_rank_le hall (connected_mono hall (show univ ⊆ Aᶜ ∪ univ from subset_union_right)) Q
    simp [hz] at hr
    simp [hz,hr] at h₂
  exact rank_product (sum_nonneg fun e _ => hw e) (sum_nonneg fun e _ => hw e)
    h₁ h₂ hp hq (h P hP Q hQ)

#print axioms two_price_factors

end RailBridge
