import ManyPairs.Length
import Prescribed.Charge

/-!
# Prices for unequal row rates

Edges in `B \ H` can have a lower rate. Vertex charges use the same row average.
-/

namespace RailBridge.Paired
open Finset Uniform
open scoped Classical
noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- One row has at most the target price and its mean vertex charge. -/
theorem rate_price_row {g : E → V × V} {a u q : ℕ} (ha : 1 ≤ a)
    {R D B H : Finset E} (hRD : Disjoint R D) (hBD : B ⊆ D) (hHB : H ⊆ B)
    (hcard : 2 * R.card + 2 ≤ D.card + B.card)
    (hq : 0 < q) {X : Fin (3 * a * q) → Finset E}
    (hX : ∀ e, (∑ i, if e ∈ X i then 1 else 0) = q *
      (if e ∈ B ∧ e ∉ H then u else if e ∈ D then a else 2 * a))
    {b : ℝ} (hb : 0 ≤ b) (w z : E → ℝ)
    (hz : ∀ e ∉ B, 0 ≤ z e)
    (hhi : ∀ e ∈ R, 2 * w e ≤ 2 * b + z e)
    (hlo : ∀ e ∈ D,
      (if e ∈ B then 2 * (a : ℝ) * b ≤
        (2 * (a : ℝ) - (if e ∈ H then (a : ℝ) else (u : ℝ))) * w e +
          (a : ℝ) * z e
      else b ≤ w e + z e))
    (hport : ∀ v, (∑ i, portCharge (X i ∩ star g v).card) ≤ 3 * a * q)
    (s : V → ℝ) (hs : ∀ v, 0 ≤ s v) :
    ∃ i, 3 * ((∑ e ∈ X i, w e) + 2 * ∑ e ∈ R \ X i, w e) + 2 * b +
        (∑ v, s v * (portCharge (X i ∩ star g v).card : ℝ)) ≤
      2 * (∑ e, w e) + ∑ e, z e + ∑ v, s v := by
  let p (e : E) := if e ∈ B ∧ e ∉ H then u else if e ∈ D then a else 2 * a
  let c (e : E) : ℝ := if e ∈ B then
    2 * (a : ℝ) - (if e ∈ H then (a : ℝ) else (u : ℝ)) else a
  have hp (e : E) : (∑ i, if e ∈ X i then 1 else 0) = q * p e := hX e
  have huseX (e : E) : Use (fun _ => 1) X e = (q : ℝ) * (p e : ℝ) := by
    unfold Use
    simpa only [Nat.cast_sum,Nat.cast_mul,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
      Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : ℝ)) (hp e)
  have huseR (e : E) : Use (fun _ => 1) (fun i => R \ X i) e =
      if e ∈ R then ((a * q : ℕ) : ℝ) else 0 := by
    by_cases heR : e ∈ R
    · have heD : e ∉ D := disjoint_left.mp hRD heR
      have heB : e ∉ B := fun he => heD (hBD he)
      have hsum : Use (fun _ => 1) X e + Use (fun _ => 1) (fun i => R \ X i) e =
          (3 * a * q : ℕ) := by
        unfold Use
        rw [← sum_add_distrib]
        apply Eq.trans (sum_congr rfl fun i _ => show
          (if e ∈ X i then (1 : ℝ) else 0) +
            (if e ∈ R \ X i then 1 else 0) = 1 by
              by_cases heX : e ∈ X i <;> simp [heR,heX])
        simp
      rw [if_pos heR]
      rw [Nat.cast_mul]
      rw [huseX] at hsum
      simp [p,heB,heD] at hsum
      linarith
    · rw [if_neg heR]
      simp [Use,heR]
  have hrows : (∑ i, ((∑ e ∈ X i, w e) + 2 * ∑ e ∈ R \ X i, w e)) =
      (q : ℝ) * (∑ e, (p e : ℝ) * w e) +
        2 * ((a * q : ℕ) : ℝ) * ∑ e ∈ R, w e := by
    have hfirst : (∑ i, ∑ e ∈ X i, w e) =
        (q : ℝ) * ∑ e, (p e : ℝ) * w e := by
      calc
        _ = ∑ i, (1 : ℝ) * ∑ e ∈ X i, w e := by simp
        _ = ∑ e, Use (fun _ => (1 : ℝ)) X e * w e :=
          (use_price (fun _ => (1 : ℝ)) X w).symm
        _ = _ := by
          rw [mul_sum]
          exact sum_congr rfl fun e _ => by rw [huseX]; ring
    have hsecond : (∑ i, ∑ e ∈ R \ X i, w e) =
        ((a * q : ℕ) : ℝ) * ∑ e ∈ R, w e := by
      calc
        _ = ∑ i, (1 : ℝ) * ∑ e ∈ R \ X i, w e := by simp
        _ = ∑ e, Use (fun _ => (1 : ℝ)) (fun i => R \ X i) e * w e :=
          (use_price (fun _ => (1 : ℝ)) (fun i => R \ X i) w).symm
        _ = _ := by
          rw [mul_sum]
          rw [sum_congr rfl fun e _ => by rw [huseR]]
          simp only [ite_mul,zero_mul]
          rw [← univ_inter R,← filter_mem_eq_inter,sum_filter]
          simp
    rw [sum_add_distrib,← mul_sum,hfirst,hsecond]
    ring
  have hpc (e : E) : (p e : ℝ) =
      2 * (a : ℝ) - if e ∈ D then c e else 0 := by
    unfold p c
    by_cases heB : e ∈ B
    · have heD := hBD heB
      by_cases heH : e ∈ H
      · simp only [heB,true_and,heH,not_true_eq_false,if_false,if_pos,heD,
          Nat.cast_ofNat,Nat.cast_mul]
        ring
      · simp only [heB,true_and,heH,not_false_eq_true,if_true,if_false,if_pos,heD,
          Nat.cast_ofNat,Nat.cast_mul]
        ring
    · have heH : e ∉ H := fun he => heB (hHB he)
      by_cases heD : e ∈ D
      · simp only [heB,false_and,if_false,heD,if_pos,Nat.cast_ofNat,Nat.cast_mul]
        ring
      · simp only [heB,false_and,if_false,heD,Nat.cast_ofNat,Nat.cast_mul]
        ring
  have hpsum : (∑ e, (p e : ℝ) * w e) =
      2 * (a : ℝ) * (∑ e, w e) - ∑ e ∈ D, c e * w e := by
    simp_rw [hpc]
    simp_rw [sub_mul]
    rw [sum_sub_distrib,← mul_sum]
    congr 1
    rw [← univ_inter D,← filter_mem_eq_inter,sum_filter]
    apply sum_congr rfl
    intro e _
    by_cases he : e ∈ D <;> simp [he]
  have hlow : (a : ℝ) * (D.card : ℝ) * b +
      (a : ℝ) * (B.card : ℝ) * b ≤
      (∑ e ∈ D, c e * w e) + (a : ℝ) * ∑ e ∈ D, z e := by
    have ha0 : 0 ≤ (a : ℝ) := by positivity
    have hlocal (e : E) (he : e ∈ D) :
        (if e ∈ B then 2 * (a : ℝ) * b else (a : ℝ) * b) ≤
          c e * w e + (a : ℝ) * z e := by
      by_cases heB : e ∈ B
      · simpa [heB,c] using hlo e he
      have hh := mul_le_mul_of_nonneg_left (show b ≤ w e + z e by
        simpa [heB] using hlo e he) ha0
      simpa [heB,c,mul_add] using hh
    have hsum := sum_le_sum (s := D) hlocal
    have hleft : (∑ e ∈ D, if e ∈ B then 2 * (a : ℝ) * b else (a : ℝ) * b) =
        (a : ℝ) * (D.card : ℝ) * b + (a : ℝ) * (B.card : ℝ) * b := by
      rw [sum_congr rfl fun e _ => show
        (if e ∈ B then 2 * (a : ℝ) * b else (a : ℝ) * b) =
        (a : ℝ) * b + if e ∈ B then (a : ℝ) * b else 0 by
          split <;> ring]
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter,filter_mem_eq_inter,
        inter_eq_right.mpr hBD,sum_const,nsmul_eq_mul]
      ring
    rw [hleft] at hsum
    simpa only [sum_add_distrib,mul_sum] using hsum
  have hhigh := sum_le_sum (s := R) hhi
  have hjoin : (∑ e ∈ R, z e) + ∑ e ∈ D, z e ≤ ∑ e, z e := by
    rw [← sum_union hRD]
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro e _ he
    exact hz e fun heB => he (mem_union_right R (hBD heB))
  have hreserve : 2 * (a : ℝ) * (∑ e ∈ R, w e) -
      (∑ e ∈ D, c e * w e) + 2 * (a : ℝ) * b ≤
        (a : ℝ) * ∑ e, z e := by
    rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at hhigh
    have hcard' : 2 * (R.card : ℝ) + 2 ≤ D.card + B.card := by
      exact_mod_cast hcard
    have ha0 : 0 ≤ (a : ℝ) := by positivity
    have hahigh := mul_le_mul_of_nonneg_left hhigh ha0
    have hj := mul_le_mul_of_nonneg_left hjoin ha0
    have hc := mul_le_mul_of_nonneg_right hcard' (mul_nonneg ha0 hb)
    linarith only [hahigh,hlow,hj,hc]
  letI : Nonempty (Fin (3 * a * q)) := ⟨⟨0,by positivity⟩⟩
  have hcost : (∑ i, (3 * ((∑ e ∈ X i, w e) +
      2 * ∑ e ∈ R \ X i, w e) + 2*b)) ≤
      ∑ _i : Fin (3 * a * q), (2 * (∑ e, w e) + ∑ e, z e) := by
    rw [sum_add_distrib,← mul_sum,hrows,sum_const,sum_const,card_univ,
      Fintype.card_fin,hpsum]
    simp only [nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
    have hq0 : 0 ≤ (q : ℝ) := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left hreserve hq0]
  have hports : (∑ i, ∑ v, s v *
      (portCharge (X i ∩ star g v).card : ℝ)) ≤
      ∑ _i : Fin (3 * a * q), ∑ v, s v := by
    rw [sum_comm]
    calc
      _ ≤ ∑ v, s v * (3 * a * q : ℕ) := by
        apply sum_le_sum
        intro v _
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (hs v)
        exact_mod_cast hport v
      _ = ∑ _i : Fin (3 * a * q), ∑ v, s v := by
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← sum_mul]
        norm_num [Nat.cast_mul]
        ring
  have havg : (∑ i, (3 * ((∑ e ∈ X i, w e) + 2 * ∑ e ∈ R \ X i, w e) +
      2 * b + ∑ v, s v * (portCharge (X i ∩ star g v).card : ℝ))) ≤
      ∑ _i : Fin (3 * a * q),
        (2 * (∑ e, w e) + ∑ e, z e + ∑ v, s v) := by
    calc
      _ = (∑ i, (3 * ((∑ e ∈ X i, w e) + 2 * ∑ e ∈ R \ X i, w e) +
          2 * b)) +
          ∑ i, ∑ v, s v * (portCharge (X i ∩ star g v).card : ℝ) :=
        sum_add_distrib
      _ ≤ (∑ _i : Fin (3 * a * q), (2 * (∑ e, w e) + ∑ e, z e)) +
          ∑ _i : Fin (3 * a * q), ∑ v, s v := add_le_add hcost hports
      _ = _ := sum_add_distrib.symm
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le univ_nonempty havg
  exact ⟨i,hi⟩

#print axioms rate_price_row

/-- The balance between a search set and its complement gives a total charge of at most `2 * b`. -/
theorem rate_price_weights {a u : ℕ} {P A H : Finset E} (hPA : P ⊆ A)
    {b : ℝ} (hb : 0 ≤ b) (w : E → ℝ)
    (hwP : ∀ e ∈ P, w e ≤ b) (hw2 : ∀ e ∉ P, 2 * b ≤ w e)
    (hbalance : 2 * (∑ e ∈ A \ P, (w e - b)) ≤ ∑ e ∈ Aᶜ, (w e - b))
    (hcase :
      (a = 2 ∧ u = 1 ∧ H ⊆ Aᶜ ∧ H.card ≤ 2) ∨
      (a = 3 ∧ u = 2 ∧ H = ∅ ∧ ∀ e ∉ A, 3 * b ≤ w e)) :
    ∃ z : E → ℝ,
      (∀ e ∈ A, 0 ≤ z e ∧ 2 * w e ≤ 2 * b + z e) ∧
      (∀ e ∉ A, 2 * (a : ℝ) * b ≤
        (2 * (a : ℝ) - (if e ∈ H then (a : ℝ) else (u : ℝ))) * w e +
          (a : ℝ) * z e) ∧
      (∑ e, z e) ≤ 2 * b := by
  let z (e : E) := if e ∈ A then (if e ∈ P then 0 else 2 * (w e - b)) else b - w e + if e ∈ H then b else 0
  have hin (e : E) (heA : e ∈ A) : 0 ≤ z e ∧ 2 * w e ≤ 2 * b + z e := by
    by_cases heP : e ∈ P
    · simp only [z,heA,heP,if_true,le_refl,true_and,add_zero]
      linarith only [hwP e heP]
    simp only [z,heA,heP,if_true,if_false]
    constructor <;> linarith only [hw2 e heP,hb]
  have hout (e : E) (heA : e ∉ A) : 2 * (a : ℝ) * b ≤
      (2 * (a : ℝ) - (if e ∈ H then (a : ℝ) else (u : ℝ))) * w e +
        (a : ℝ) * z e := by
    have heP : e ∉ P := fun he => heA (hPA he)
    rw [show z e = b - w e + if e ∈ H then b else 0 by simp [z,heA]]
    rcases hcase with hcase | hcase
    · obtain ⟨rfl,rfl,hHA,_⟩ := hcase
      by_cases heH : e ∈ H
      · simp only [heH,if_true,Nat.cast_ofNat]
        ring_nf
        exact le_rfl
      simp only [heH,if_false,Nat.cast_ofNat]
      have hw := hw2 e heP
      ring_nf
      linarith
    · obtain ⟨rfl,rfl,rfl,hw3⟩ := hcase
      simp only [not_mem_empty,if_false,Nat.cast_ofNat]
      ring_nf
      linarith only [hw3 e heA]
  have hsum : ∑ e, z e =
      2 * (∑ e ∈ A \ P, (w e - b)) - (∑ e ∈ Aᶜ, (w e - b)) +
        (H.card : ℝ) * b := by
    rw [← sum_add_sum_compl A z]
    have hA : (∑ e ∈ A, z e) = 2 * ∑ e ∈ A \ P, (w e - b) := by
      rw [show A \ P = A.filter (fun e => e ∉ P) by ext; simp]
      rw [sum_filter,mul_sum]
      refine sum_congr rfl fun e he => ?_
      by_cases hp : e ∈ P <;> simp [z,he,hp]
    have hAc : (∑ e ∈ Aᶜ, z e) = -(∑ e ∈ Aᶜ, (w e - b)) +
        (H.card : ℝ) * b := by
      have hHA : H ⊆ Aᶜ := by
        rcases hcase with hcase | hcase
        · exact hcase.2.2.1
        rw [hcase.2.2.1]
        exact empty_subset _
      rw [sum_congr rfl fun e he => show z e = b - w e + if e ∈ H then b else 0 by
        simp [z,mem_compl.mp he]]
      rw [sum_add_distrib]
      have hfirst : (∑ e ∈ Aᶜ, (b - w e)) = -(∑ e ∈ Aᶜ, (w e - b)) := by
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro e _
        ring
      rw [hfirst,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hHA,
        sum_const,nsmul_eq_mul]
    rw [hA,hAc]
    ring
  refine ⟨z,hin,hout,?_⟩
  rw [hsum]
  have hcore : 2 * (∑ e ∈ A \ P, (w e - b)) - (∑ e ∈ Aᶜ, (w e - b)) ≤ 0 := by
    linarith only [hbalance]
  rcases hcase with hcase | hcase
  · have hH : (H.card : ℝ) ≤ 2 := by exact_mod_cast hcase.2.2.2
    nlinarith only [hcore,mul_le_mul_of_nonneg_right hH hb]
  · have hzero : (H.card : ℝ) * b = 0 := by rw [hcase.2.2.1,card_empty]; norm_num
    linarith only [hcore,hzero,hb]

#print axioms rate_price_weights

end
end RailBridge.Paired
