import LeafSpacing

/-!
# Two end regions at one tree node

For a single label, two more cuts are necessary if the price error is zero.
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

variable {A B : Finset V} {P : Multiset (Finset V)} {q : V → ℕ} {D : V → V → ℕ}

private def toward (P : Multiset (Finset V)) : V → V → V → ℝ :=
  (P.map fun S => sends Sᶜ).sum

private theorem toward_cons (S : Finset V) (P : Multiset (Finset V)) :
    toward (S ::ₘ P) = sends Sᶜ + toward P := by
  simp [toward]

private theorem toward_nonneg (P : Multiset (Finset V)) (a b c : V) :
    0 ≤ toward P a b c := by
  induction P using Multiset.induction_on with
  | empty => simp [toward]
  | cons S P ih =>
    rw [toward_cons,Pi.add_apply,Pi.add_apply,Pi.add_apply]
    unfold sends
    split <;> linarith

private theorem toward_congr (P : Multiset (Finset V)) {a b c i j l : V}
    (h : ∀ S, hits S i j l = hits S a b c) :
    toward P i j l = toward P a b c := by
  induction P using Multiset.induction_on with
  | empty => simp [toward]
  | cons S P ih => simp [toward_cons,sends,h,ih]

private theorem toward_upper (hu : TripleWeights U) (hP : ∀ S ∈ P, large S) :
    weigh U (toward P) ≤ 2 * P.card + 2 * totalSpare U P := by
  induction P using Multiset.induction_on with
  | empty => simp [toward,totalSpare]
  | cons S P ih =>
    have h := ih (fun T ht => hP T (by simp [ht]))
    have hs := sends_lower hu (hP S (by simp))
    rw [toward_cons,map_add,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
    unfold totalSpare spare at *
    rw [Multiset.map_cons,Multiset.sum_cons]
    linarith

private theorem toward_eq {a : V} (h : ∀ S ∈ P, a ∉ S) (b c : V) :
    (lengthSum P a b : ℝ) + lengthSum P a c =
      lengthSum P b c + 2 * toward P a b c := by
  induction P using Multiset.induction_on with
  | empty => simp [lengthSum,toward]
  | cons S P ih =>
    have ha := h S (by simp)
    have hi := ih (fun T ht => h T (by simp [ht]))
    have he : (across S a b : ℝ) + across S a c = across S b c + 2 * sends Sᶜ a b c := by
      by_cases hb : b ∈ S <;> by_cases hc : c ∈ S <;>
        norm_num [across,sends,hits,ha,hb,hc]
    rw [toward_cons]
    simp only [Pi.add_apply,lengthSum,Multiset.map_cons,Multiset.sum_cons,Nat.cast_add] at hi ⊢
    linarith

omit [Fintype V] in
private theorem near_length (hab : Disjoint A B)
    (hp : ∀ S ∈ P, Disjoint A S ∧ Disjoint B S)
    (hd : ∀ a b, D a b = across A a b + across B a b + lengthSum P a b)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) : D a b = 2 := by
  have hz : lengthSum P a b = 0 := by
    apply Multiset.sum_eq_zero
    intro z hz
    obtain ⟨S,hS,rfl⟩ := Multiset.mem_map.mp hz
    simp [across,disjoint_left.mp (hp S hS).1 ha,disjoint_left.mp (hp S hS).2 hb]
  simp [hd,hz,across,ha,hb,disjoint_left.mp hab ha,disjoint_left.mp hab.symm hb]

omit [Fintype V] [DecidableEq V] in
private theorem arm_error_even {k : ℕ} (hk : 0 < k)
    (he : ∀ i j, Even (D i j + q i + q j)) (i j : V) :
    Even (armError k q D i j) := by
  have ht := arm_total hk q D i j (he i j)
  rw [mul_assoc] at ht
  obtain ⟨m,hm⟩ := he i j
  refine ⟨k * armPrice k q D i j - m, ?_⟩
  omega

omit [Fintype V] in
private theorem near_avoids {k : ℕ} (hk : 0 < k) (hk3 : 3 ≤ k)
    (he : ∀ i j, Even (D i j + q i + q j))
    (ha : ∀ i ∈ A, k ∣ q i) (hb : ∀ i ∈ B, k ∣ q i)
    (hab : Disjoint A B) (hp : ∀ S ∈ P, Disjoint A S ∧ Disjoint B S)
    (hd : ∀ a b, D a b = across A a b + across B a b + lengthSum P a b)
    {i j l : V} (hi : i ∈ A) (hj : j ∉ A) (hl : l ∉ A) (hsmall : triError k q D i j l < 2) :
    j ∉ B := by
  intro hjB
  have hiB := disjoint_left.mp hab hi
  have hdij := near_length hab hp hd hi hjB
  have hk2 : ¬ k ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hqij : k ∣ q i + q j := Nat.dvd_add (ha i hi) (hb j hjB)
  have hnij : ¬ k ∣ D i j + q i + q j := by
    rw [hdij]
    intro hdiv
    apply hk2
    apply (Nat.dvd_add_left hqij).mp
    simpa [Nat.add_assoc] using hdiv
  have herrij := edge_error_of hk he hnij
  by_cases hlB : l ∈ B
  · have hdil := near_length hab hp hd hi hlB
    have hqil : k ∣ q i + q l := Nat.dvd_add (ha i hi) (hb l hlB)
    have hnil : ¬ k ∣ D i l + q i + q l := by
      rw [hdil]
      intro hdiv
      apply hk2
      apply (Nat.dvd_add_left hqil).mp
      simpa [Nat.add_assoc] using hdiv
    have herril := edge_error_of hk he hnil
    unfold triError at hsmall
    have hsum : (4 : ℝ) ≤ armError k q D i j + armError k q D i l +
        armError k q D j l := by exact_mod_cast (show 4 ≤ armError k q D i j +
      armError k q D i l + armError k q D j l by omega)
    linarith
  have hlen : lengthSum P i l = lengthSum P j l := by
    unfold lengthSum
    congr 1
    apply Multiset.map_congr rfl
    intro S hS
    simp [across,disjoint_left.mp (hp S hS).1 hi,disjoint_left.mp (hp S hS).2 hjB]
  have hdil : D i l = D j l := by
    rw [hd,hd]
    simp [across,hi,hj,hl,hiB,hjB,hlB,hlen]
  have hsum : armError k q D i j + armError k q D i l + armError k q D j l < 4 := by
    unfold triError at hsmall
    exact_mod_cast (show (armError k q D i j : ℝ) + armError k q D i l +
      armError k q D j l < 4 by linarith)
  obtain ⟨eij,heij⟩ := arm_error_even hk he i j
  obtain ⟨eil,heil⟩ := arm_error_even hk he i l
  obtain ⟨ejl,hejl⟩ := arm_error_even hk he j l
  have hij2 : armError k q D i j = 2 := by omega
  have hil0 : armError k q D i l = 0 := by omega
  have hjl0 : armError k q D j l = 0 := by omega
  have htil := arm_total hk q D i l (he i l)
  have htjl := arm_total hk q D j l (he j l)
  have htij := arm_total hk q D i j (he i j)
  have hdivil : 2 * k ∣ D i l + q i + q l := by
    refine ⟨armPrice k q D i l, ?_⟩
    rw [hil0,zero_add] at htil
    simpa [mul_assoc] using htil
  have hdivjl : 2 * k ∣ D j l + q j + q l := by
    refine ⟨armPrice k q D j l, ?_⟩
    rw [hjl0,zero_add] at htjl
    simpa [mul_assoc] using htjl
  have hqmod : q i ≡ q j [MOD 2 * k] := by
    have hm : D i l + q i + q l ≡ D j l + q j + q l [MOD 2 * k] :=
      hdivil.modEq_zero_nat.trans hdivjl.modEq_zero_nat.symm
    have hm' : q i + (D i l + q l) ≡ q j + (D i l + q l) [MOD 2 * k] := by
      simpa [hdil, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hm
    exact Nat.ModEq.add_right_cancel' (D i l + q l) hm'
  have htwoq : 2 * k ∣ 2 * q j := Nat.mul_dvd_mul_left 2 (hb j hjB)
  have hqsum : 2 * k ∣ q i + q j := by
    apply Nat.modEq_zero_iff_dvd.mp
    exact (hqmod.add_right (q j)).trans (by simpa [two_mul] using htwoq.modEq_zero_nat)
  have hnear : 2 * k ∣ (D i j + q i + q j) + 2 := by
    refine ⟨armPrice k q D i j, ?_⟩
    rw [hij2] at htij
    simpa [mul_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using htij
  have hfour : 2 * k ∣ 4 := by
    apply (Nat.dvd_add_left hqsum).mp
    simpa [hdij, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hnear
  exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 4) (by omega : 4 < 2 * k)) hfour

private theorem near_send {k : ℕ} (hk : 0 < k) (hk3 : 3 ≤ k)
    (hs : ∀ i j, D i j = D j i)
    (he : ∀ i j, Even (D i j + q i + q j))
    (ha : ∀ i ∈ A, k ∣ q i) (hb : ∀ i ∈ B, k ∣ q i)
    (hab : Disjoint A B) (hp : ∀ S ∈ P, Disjoint A S ∧ Disjoint B S)
    (hd : ∀ a b, D a b = across A a b + across B a b + lengthSum P a b)
    (a b c : V) (hA : hits A a b c = 1)
    (herr : triError k q D a b c < 2) :
    hits B a b c = 0 ∧ 2 ≤ toward P a b c + 2 * triError k q D a b c := by
  obtain ⟨i,j,l,hi,hj,hl,hh,hu⟩ := sends_witness (k := k) q hs hA
  have hsmall : triError k q D i j l < 2 := hu.trans_lt herr
  have hbi := disjoint_left.mp hab hi
  have hbj := near_avoids hk hk3 he ha hb hab hp hd hi hj hl hsmall
  have hbl : l ∉ B := by
    have hsmall' : triError k q D i l j < 2 := by
      rw [triError_right hs q k i j l]
      exact hsmall
    exact near_avoids hk hk3 he ha hb hab hp hd hi hl hj hsmall'
  rw [← hh,← toward_congr P hh,← hu]
  refine ⟨by simp [hits,hbi,hbj,hbl],?_⟩
  by_cases h : triError k q D i j l < 1
  · have hleg := neutral_leg hk he h (ha i hi)
    have hpos : D j l + 2 ≤ D i j + D i l := by
      have htri := lengthSum_triangle P j i l
      rw [length_symm P j i] at htri
      simp [hd,across,hi,hj,hl,hbi,hbj,hbl]
      omega
    have heven := he i j
    have heven' := he i l
    have heven'' := he j l
    rw [Nat.even_iff] at heven heven' heven''
    have hperiod : (D j l : ℝ) + 2 * k ≤ D i j + (D i l : ℝ) := by
      have hperiod' : D j l + 2 * k ≤ D i j + D i l := by
        have hm : D i j + D i l ≡ D j l [MOD 2 * k] := hleg
        have hdvd : 2 * k ∣ D i j + D i l - D j l :=
          (Nat.modEq_iff_dvd' (by omega)).mp hm.symm
        have hpos' : 0 < D i j + D i l - D j l := by omega
        have hlarge := Nat.le_of_dvd hpos' hdvd
        omega
      exact_mod_cast hperiod'
    have hcut := toward_eq (P := P) (a := i) (fun S hS => disjoint_left.mp (hp S hS).1 hi) j l
    simp [hd,across,hi,hj,hl,hbi,hbj,hbl] at hperiod
    have hkreal : (6 : ℝ) ≤ 2 * k := by exact_mod_cast (show 6 ≤ 2 * k by omega)
    linarith only [hcut,hperiod,hkreal,triError_nonneg k q D i j l]
  linarith [toward_nonneg P i j l]

theorem sibling_tips {k : ℕ} (hu : TripleWeights U) (hk3 : 3 ≤ k)
    (hs : ∀ i j, D i j = D j i) (he : ∀ i j, Even (D i j + q i + q j))
    (hA : large A) (hB : large B)
    (ha : ∀ i ∈ A, k ∣ q i) (hb : ∀ i ∈ B, k ∣ q i)
    (hab : Disjoint A B) (hp : ∀ S ∈ P, Disjoint A S ∧ Disjoint B S)
    (hP : ∀ S ∈ P, large S)
    (hd : ∀ a b, D a b = across A a b + across B a b + lengthSum P a b) :
    4 ≤ weigh U (triError k q D) + spare U A + spare U B + totalSpare U P + (P.card : ℝ) := by
  have hk : 0 < k := by omega
  have hd' (i j : V) : D i j = across B i j + across A i j + lengthSum P i j := by
    rw [hd,add_comm (across A _ _)]
  have h : weigh U ((2:ℝ) • (sends A + sends B)) ≤
      weigh U (toward P + (2:ℝ) • triError k q D) := by
    apply weigh_le hu
    intro a b c
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,sends]
    have hn := toward_nonneg P a b c
    by_cases herr : triError k q D a b c < 2
    · by_cases h1 : hits A a b c = 1
      · obtain ⟨hz,hl⟩ := near_send hk hk3 hs he ha hb hab hp hd a b c h1 herr
        simpa [h1,hz] using hl
      by_cases h2 : hits B a b c = 1
      · obtain ⟨_,hl⟩ := near_send hk hk3 hs he hb ha hab.symm (fun S hS => (hp S hS).symm)
          hd' a b c h2 herr
        simpa [h1,h2] using hl
      simp [h1,h2]
      exact add_nonneg hn (by exact mul_nonneg (by norm_num) (triError_nonneg k q D a b c))
    split_ifs <;> linarith
  simp only [map_add,map_smul,smul_eq_mul] at h
  linarith [sends_lower hu hA,sends_lower hu hB,toward_upper hu hP]

#print axioms sibling_tips
end
end HalfCuts
