import OddBudget

namespace HalfCuts

open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private def aloneIn (S : Finset V) (a b c : V) : ℕ :=
  if a ∈ S ∧ b ∉ S ∧ c ∉ S then 1 else 0

private def aloneOut (S : Finset V) (a b c : V) : ℕ :=
  if a ∉ S ∧ b ∈ S ∧ c ∈ S then 1 else 0

omit [Fintype V] in
private theorem leg_decomposition (K : Multiset (Finset V)) (a b c : V) :
    lengthSum K a b + lengthSum K a c = lengthSum K b c +
      2 * ((K.map fun S => aloneIn S a b c).sum +
        (K.map fun S => aloneOut S a b c).sum) := by
  induction K using Multiset.induction_on with
  | empty => simp [lengthSum]
  | cons S K ih =>
      simp only [lengthSum_cons, Multiset.map_cons, Multiset.sum_cons]
      have hs : across S a b + across S a c = across S b c +
          2 * (aloneIn S a b c + aloneOut S a b c) := by
        by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S <;>
          norm_num [across, aloneIn, aloneOut, ha, hb, hc]
      omega

omit [Fintype V] in
private theorem payment_decomposition (K : Multiset (Finset V)) (a b c : V) :
    membershipPayment K a + ((K.map fun S => aloneOut S a b c).sum : ℝ) =
      majorityPayment K a b c + ((K.map fun S => aloneIn S a b c).sum : ℝ) := by
  induction K using Multiset.induction_on with
  | empty => simp [membershipPayment, majorityPayment]
  | cons S K ih =>
      simp only [membershipPayment, majorityPayment, Multiset.map_cons, Multiset.sum_cons,
        Nat.cast_add]
      have hs : (if a ∈ S then (1 : ℝ) else 0) + (aloneOut S a b c : ℝ) =
          (majorityBit S a b c : ℝ) + (aloneIn S a b c : ℝ) := by
        by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S <;>
          norm_num [majorityBit, hits, aloneIn, aloneOut, ha, hb, hc]
      have ih' :
          (K.map fun S => if a ∈ S then (1 : ℝ) else 0).sum +
              ((K.map fun S => aloneOut S a b c).sum : ℝ) =
            (K.map fun S => (majorityBit S a b c : ℝ)).sum +
              ((K.map fun S => aloneIn S a b c).sum : ℝ) := by
        simpa only [membershipPayment, majorityPayment] using ih
      linarith

omit [Fintype V] in
private theorem alone_sum_eq_sends (K : Multiset (Finset V)) (a b c : V) :
    (((K.map fun S => aloneIn S a b c).sum : ℕ) : ℝ) +
        (((K.map fun S => aloneIn S b a c).sum : ℕ) : ℝ) +
        (((K.map fun S => aloneIn S c a b).sum : ℕ) : ℝ) =
      (K.map fun S => sends S a b c).sum := by
  induction K using Multiset.induction_on with
  | empty => simp
  | cons S K ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Nat.cast_add]
      have hs : (aloneIn S a b c : ℝ) + (aloneIn S b a c : ℝ) +
          (aloneIn S c a b : ℝ) = sends S a b c := by
        by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S <;>
          norm_num [aloneIn, sends, hits, ha, hb, hc]
      linarith

omit [Fintype V] in
private theorem lengthSum_symm (K : Multiset (Finset V)) (a b : V) :
    lengthSum K a b = lengthSum K b a := by
  unfold lengthSum
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro S _
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [across, ha, hb]

omit [Fintype V] in
private theorem majorityPayment_swap (K : Multiset (Finset V)) (a b c : V) :
    majorityPayment K b a c = majorityPayment K a b c := by
  unfold majorityPayment
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro S _
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S <;>
    norm_num [majorityBit, hits, ha, hb, hc]

omit [Fintype V] in
private theorem majorityPayment_rotate (K : Multiset (Finset V)) (a b c : V) :
    majorityPayment K c a b = majorityPayment K a b c := by
  unfold majorityPayment
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro S _
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S <;>
    norm_num [majorityBit, hits, ha, hb, hc]

omit [Fintype V] in
private theorem one_le_aloneIn (K : Multiset (Finset V)) (a b c : V)
    (hpay : majorityPayment K a b c ≤ membershipPayment K a)
    (hleg : lengthSum K b c < lengthSum K a b + lengthSum K a c) :
    1 ≤ (K.map fun S => aloneIn S a b c).sum := by
  let A := (K.map fun S => aloneIn S a b c).sum
  let B := (K.map fun S => aloneOut S a b c).sum
  have hlength := leg_decomposition K a b c
  have hpositive : 0 < A + B := by
    dsimp [A, B]
    omega
  have hpayment := payment_decomposition K a b c
  have hcast : (B : ℝ) ≤ (A : ℝ) := by
    dsimp [A, B]
    linarith
  have hBA : B ≤ A := by exact_mod_cast hcast
  omega

omit [Fintype V] in
/-- Positive legs from members of `H` require sufficient oriented splits. -/
theorem hits_le_send_sum (K : Multiset (Finset V)) (H : Finset V) (a b c : V)
    (hpay : ∀ v ∈ H, majorityPayment K a b c ≤ membershipPayment K v)
    (ha : a ∈ H → lengthSum K b c < lengthSum K a b + lengthSum K a c)
    (hb : b ∈ H → lengthSum K a c < lengthSum K a b + lengthSum K b c)
    (hc : c ∈ H → lengthSum K a b < lengthSum K a c + lengthSum K b c) :
    (hits H a b c : ℝ) ≤ (K.map fun S => sends S a b c).sum := by
  let A := (K.map fun S => aloneIn S a b c).sum
  let B := (K.map fun S => aloneIn S b a c).sum
  let C := (K.map fun S => aloneIn S c a b).sum
  have hA : (if a ∈ H then 1 else 0) ≤ A := by
    by_cases h : a ∈ H
    · simp only [if_pos h]
      exact one_le_aloneIn K a b c (hpay a h) (ha h)
    · simp [h]
  have hB : (if b ∈ H then 1 else 0) ≤ B := by
    by_cases h : b ∈ H
    · simp only [if_pos h]
      apply one_le_aloneIn K b a c
      · rw [majorityPayment_swap K a b c]
        exact hpay b h
      · rw [lengthSum_symm K b a]
        exact hb h
    · simp [h]
  have hC : (if c ∈ H then 1 else 0) ≤ C := by
    by_cases h : c ∈ H
    · simp only [if_pos h]
      apply one_le_aloneIn K c a b
      · rw [majorityPayment_rotate K a b c]
        exact hpay c h
      · rw [lengthSum_symm K c a, lengthSum_symm K c b]
        exact hc h
    · simp [h]
  have hsend := alone_sum_eq_sends K a b c
  have hsum :
      (if a ∈ H then 1 else 0) + (if b ∈ H then 1 else 0) +
          (if c ∈ H then 1 else 0) ≤ A + B + C := by omega
  calc
    (hits H a b c : ℝ) =
        (((if a ∈ H then 1 else 0) + (if b ∈ H then 1 else 0) +
          (if c ∈ H then 1 else 0) : ℕ) : ℝ) := rfl
    _ ≤ ((A + B + C : ℕ) : ℝ) := by exact_mod_cast hsum
    _ = (K.map fun S => sends S a b c).sum := by
      push_cast
      exact hsend

#print axioms hits_le_send_sum

end
end HalfCuts
