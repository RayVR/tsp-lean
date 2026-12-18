import TerminalCharge
import LeafSpacing
import Mathlib.Tactic

/-!
# Charges at terminal regions with a nonzero residue

A non-neutral terminal group gives two units through the triangle error and spare value.
Two disjoint terminal groups give four units without duplicate triangle error.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {U : V → V → V → ℝ}

omit [Fintype V] [DecidableEq V] in
private theorem neutral_pair
    {k : ℕ} (hk : 0 < k)
    (q : V → ℕ) (D : V → V → ℕ)
    (hs : ∀ i j, D i j = D j i)
    (he : ∀ i j, Even (D i j + q i + q j))
    (A : Finset V)
    (ha0 : ∀ i ∈ A, ∀ j ∈ A, D i j = 0 ∧ ∀ v, D i v = D j v)
    {a b c : V} (ha : a ∈ A) (hb : b ∈ A)
    (ht : triError k q D a b c < 1) :
    k ∣ q a ∧ k ∣ q b := by
  have hab := ha0 a ha b hb
  have hba := ha0 b hb a ha
  constructor
  · exact zero_dist_neutral_of hk he ht (by rw [hab.1, hab.2 c, zero_add])
  · have ht' : triError k q D b a c < 1 := by
      rw [triError_left hs q k a b c]
      exact ht
    exact zero_dist_neutral_of hk he ht' (by rw [hba.1, hba.2 c, zero_add])

omit [Fintype V] [DecidableEq V] in
private theorem two_neutral_error
    {k : ℕ} (hk : 0 < k)
    (q : V → ℕ) (D : V → V → ℕ)
    (he : ∀ i j, Even (D i j + q i + q j))
    (A : Finset V)
    (ha0 : ∀ i ∈ A, ∀ j ∈ A, D i j = 0 ∧ ∀ v, D i v = D j v)
    {a b c : V} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hna : k ∣ q a) (hnb : k ∣ q b) (hnc : ¬ k ∣ q c) :
    2 ≤ triError k q D a b c := by
  have hac : D a c = 0 := (ha0 a ha c hc).1
  have hbc : D b c = 0 := (ha0 b hb c hc).1
  have hnae : ¬ k ∣ D a c + q a + q c := by
    rw [hac]
    intro hsum
    apply hnc
    apply (Nat.dvd_add_left hna).mp
    simpa [Nat.add_comm] using hsum
  have hnbe : ¬ k ∣ D b c + q b + q c := by
    rw [hbc]
    intro hsum
    apply hnc
    apply (Nat.dvd_add_left hnb).mp
    simpa [Nat.add_comm] using hsum
  have hea := edge_error_of hk he hnae
  have heb := edge_error_of hk he hnbe
  have hsum : (4 : ℝ) ≤ armError k q D a b + armError k q D a c +
      armError k q D b c := by
    exact_mod_cast (show 4 ≤ armError k q D a b + armError k q D a c +
      armError k q D b c by omega)
  unfold triError
  linarith

omit [Fintype V] in
private theorem tipCharge_le_error
    {k : ℕ} (hk : 0 < k)
    (q : V → ℕ) (D : V → V → ℕ)
    (hs : ∀ i j, D i j = D j i)
    (he : ∀ i j, Even (D i j + q i + q j))
    (A : Finset V)
    (ha0 : ∀ i ∈ A, ∀ j ∈ A, D i j = 0 ∧ ∀ v, D i v = D j v)
    (a b c : V) :
    tipCharge A (A.filter fun v => k ∣ q v) a b c ≤ triError k q D a b c := by
  let N := A.filter fun v => k ∣ q v
  change tipCharge A N a b c ≤ _
  unfold tipCharge
  split_ifs with htwo hone
  · obtain ⟨ha, hb, hc⟩ := hits_all.mp htwo.1
    have hN : hits N a b c = 2 := htwo.2
    by_cases hna : k ∣ q a
    · by_cases hnb : k ∣ q b
      · have hnc : ¬ k ∣ q c := by
          intro hnc
          simp [N, hits, ha, hb, hc, hna, hnb, hnc] at hN
        exact two_neutral_error hk q D he A ha0 ha hb hc hna hnb hnc
      · have hnc : k ∣ q c := by
          by_contra hnc
          simp [N, hits, ha, hb, hc, hna, hnb, hnc] at hN
        have h := two_neutral_error hk q D he A ha0 ha hc hb hna hnc hnb
        rw [triError_right hs q k a b c] at h
        exact h
    · by_cases hnb : k ∣ q b
      · have hnc : k ∣ q c := by
          by_contra hnc
          simp [N, hits, ha, hb, hc, hna, hnb, hnc] at hN
        have h := two_neutral_error hk q D he A ha0 hb hc ha hnb hnc hna
        rw [triError_right hs q k b a c, triError_left hs q k a b c] at h
        exact h
      · by_cases hnc : k ∣ q c
        · simp [N, hits, ha, hb, hc, hna, hnb, hnc] at hN
        · simp [N, hits, ha, hb, hc, hna, hnb, hnc] at hN
  · by_contra herror
    have ht : triError k q D a b c < 1 := lt_of_not_ge herror
    have hA : 2 ≤ hits A a b c := hone.1
    have hN : hits N a b c < 2 := hone.2
    have hpairs : (a ∈ A ∧ b ∈ A) ∨ (a ∈ A ∧ c ∈ A) ∨ (b ∈ A ∧ c ∈ A) := by
      by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> by_cases hc : c ∈ A <;>
        simp_all [hits]
    rcases hpairs with hab | hac | hbc
    · obtain ⟨hna, hnb⟩ := neutral_pair hk q D hs he A ha0 hab.1 hab.2 ht
      have hnaN : a ∈ N := by simp [N, hab.1, hna]
      have hnbN : b ∈ N := by simp [N, hab.2, hnb]
      simp [hits, hnaN, hnbN] at hN
    · have ht' : triError k q D a c b < 1 := by
        rw [triError_right hs q k a b c]
        exact ht
      obtain ⟨hna, hnc⟩ := neutral_pair hk q D hs he A ha0 hac.1 hac.2 ht'
      have hnaN : a ∈ N := by simp [N, hac.1, hna]
      have hncN : c ∈ N := by simp [N, hac.2, hnc]
      simp [hits, hnaN, hncN] at hN
      omega
    · have ht' : triError k q D b c a < 1 := by
        rw [triError_right hs q k b a c, triError_left hs q k a b c]
        exact ht
      obtain ⟨hnb, hnc⟩ := neutral_pair hk q D hs he A ha0 hbc.1 hbc.2 ht'
      have hnbN : b ∈ N := by simp [N, hbc.1, hnb]
      have hncN : c ∈ N := by simp [N, hbc.2, hnc]
      simp [hits, hnbN, hncN] at hN
      omega
  · exact triError_nonneg k q D a b c

omit [Fintype V] [DecidableEq V] in
private theorem neutral_filter_strict
    (k : ℕ) (q : V → ℕ) (A : Finset V) (hna : ¬ ∀ a ∈ A, k ∣ q a) :
    A.filter (fun v => k ∣ q v) ⊂ A := by
  rw [ssubset_iff_subset_ne]
  refine ⟨filter_subset _ _, ?_⟩
  intro heq
  apply hna
  intro a ha
  have : a ∈ A.filter fun v => k ∣ q v := by simpa [heq] using ha
  exact (mem_filter.mp this).2

omit [Fintype V] in
private theorem tipCharge_sum_le_error
    {k : ℕ} (hk : 0 < k)
    (q : V → ℕ) (D : V → V → ℕ)
    (hs : ∀ i j, D i j = D j i)
    (he : ∀ i j, Even (D i j + q i + q j))
    (A B : Finset V) (hd : Disjoint A B)
    (ha0 : ∀ i ∈ A, ∀ j ∈ A, D i j = 0 ∧ ∀ v, D i v = D j v)
    (hb0 : ∀ i ∈ B, ∀ j ∈ B, D i j = 0 ∧ ∀ v, D i v = D j v)
    (a b c : V) :
    tipCharge A (A.filter fun v => k ∣ q v) a b c +
      tipCharge B (B.filter fun v => k ∣ q v) a b c ≤ triError k q D a b c := by
  have hdis := hits_disjoint hd a b c
  by_cases hA : 2 ≤ hits A a b c
  · have hB : ¬ 2 ≤ hits B a b c := by omega
    have hB3 : hits B a b c ≠ 3 := by omega
    have hz : tipCharge B (B.filter fun v => k ∣ q v) a b c = 0 := by
      simp [tipCharge, hB, hB3]
    rw [hz, add_zero]
    exact tipCharge_le_error hk q D hs he A ha0 a b c
  · have hz : tipCharge A (A.filter fun v => k ∣ q v) a b c = 0 := by
      have hA3 : hits A a b c ≠ 3 := by omega
      simp [tipCharge, hA, hA3]
    rw [hz, zero_add]
    exact tipCharge_le_error hk q D hs he B hb0 a b c

/-- A non-neutral terminal group gives two units of triangle error and spare value. -/
theorem charged_tip {k : ℕ} (hu : TripleWeights U) (hk : 0 < k)
    (q : V → ℕ) (D : V → V → ℕ)
    (hs : ∀ i j, D i j = D j i)
    (he : ∀ i j, Even (D i j + q i + q j))
    (A : Finset V) (ha : large A)
    (ha0 : ∀ i ∈ A, ∀ j ∈ A, D i j = 0 ∧ ∀ v, D i v = D j v)
    (hna : ¬ ∀ a ∈ A, k ∣ q a) :
    2 ≤ weigh U (triError k q D) + spare U A := by
  let N := A.filter fun v => k ∣ q v
  have hcharge := terminal_charge hu ha (neutral_filter_strict k q A hna)
  have hle := weigh_le hu (tipCharge_le_error hk q D hs he A ha0)
  change 2 ≤ spare U A + weigh U (tipCharge A N) at hcharge
  change weigh U (tipCharge A N) ≤ weigh U (triError k q D) at hle
  linarith

/-- Two disjoint non-neutral terminal groups give four units without duplicate error. -/
theorem charged_tips {k : ℕ} (hu : TripleWeights U) (hk : 0 < k)
    (q : V → ℕ) (D : V → V → ℕ)
    (hs : ∀ i j, D i j = D j i)
    (he : ∀ i j, Even (D i j + q i + q j))
    (A B : Finset V) (ha : large A) (hb : large B) (hd : Disjoint A B)
    (ha0 : ∀ i ∈ A, ∀ j ∈ A, D i j = 0 ∧ ∀ v, D i v = D j v)
    (hb0 : ∀ i ∈ B, ∀ j ∈ B, D i j = 0 ∧ ∀ v, D i v = D j v)
    (hna : ¬ ∀ a ∈ A, k ∣ q a) (hnb : ¬ ∀ b ∈ B, k ∣ q b) :
    4 ≤ weigh U (triError k q D) + spare U A + spare U B := by
  let NA := A.filter fun v => k ∣ q v
  let NB := B.filter fun v => k ∣ q v
  have hA := terminal_charge hu ha (neutral_filter_strict k q A hna)
  have hB := terminal_charge hu hb (neutral_filter_strict k q B hnb)
  have hle := weigh_le hu (tipCharge_sum_le_error hk q D hs he A B hd ha0 hb0)
  change 2 ≤ spare U A + weigh U (tipCharge A NA) at hA
  change 2 ≤ spare U B + weigh U (tipCharge B NB) at hB
  change weigh U (tipCharge A NA + tipCharge B NB) ≤ weigh U (triError k q D) at hle
  rw [map_add] at hle
  linarith

omit [Fintype V] in
private theorem tipCharge_three_sum_le_error
    {k : ℕ} (hk : 0 < k)
    (q : V → ℕ) (D : V → V → ℕ)
    (hs : ∀ i j, D i j = D j i)
    (he : ∀ i j, Even (D i j + q i + q j))
    (A B C : Finset V) (hab : Disjoint A B) (hac : Disjoint A C)
    (hbc : Disjoint B C)
    (ha0 : ∀ i ∈ A, ∀ j ∈ A, D i j = 0 ∧ ∀ v, D i v = D j v)
    (hb0 : ∀ i ∈ B, ∀ j ∈ B, D i j = 0 ∧ ∀ v, D i v = D j v)
    (hc0 : ∀ i ∈ C, ∀ j ∈ C, D i j = 0 ∧ ∀ v, D i v = D j v)
    (a b c : V) :
    tipCharge A (A.filter fun v => k ∣ q v) a b c +
        tipCharge B (B.filter fun v => k ∣ q v) a b c +
        tipCharge C (C.filter fun v => k ∣ q v) a b c ≤
      triError k q D a b c := by
  have hAB := hits_disjoint hab a b c
  have hAC := hits_disjoint hac a b c
  have hBC := hits_disjoint hbc a b c
  by_cases hA : 2 ≤ hits A a b c
  · have hB : ¬2 ≤ hits B a b c := by omega
    have hC : ¬2 ≤ hits C a b c := by omega
    have hB3 : hits B a b c ≠ 3 := by omega
    have hC3 : hits C a b c ≠ 3 := by omega
    rw [show tipCharge B (B.filter fun v => k ∣ q v) a b c = 0 by
      simp [tipCharge, hB, hB3],
      show tipCharge C (C.filter fun v => k ∣ q v) a b c = 0 by
        simp [tipCharge, hC, hC3], add_zero, add_zero]
    exact tipCharge_le_error hk q D hs he A ha0 a b c
  by_cases hB : 2 ≤ hits B a b c
  · have hA3 : hits A a b c ≠ 3 := by omega
    have hC : ¬2 ≤ hits C a b c := by omega
    have hC3 : hits C a b c ≠ 3 := by omega
    rw [show tipCharge A (A.filter fun v => k ∣ q v) a b c = 0 by
      simp [tipCharge, hA, hA3],
      show tipCharge C (C.filter fun v => k ∣ q v) a b c = 0 by
        simp [tipCharge, hC, hC3], zero_add, add_zero]
    exact tipCharge_le_error hk q D hs he B hb0 a b c
  · have hA3 : hits A a b c ≠ 3 := by omega
    have hB3 : hits B a b c ≠ 3 := by omega
    rw [show tipCharge A (A.filter fun v => k ∣ q v) a b c = 0 by
      simp [tipCharge, hA, hA3],
      show tipCharge B (B.filter fun v => k ∣ q v) a b c = 0 by
        simp [tipCharge, hB, hB3], zero_add, zero_add]
    exact tipCharge_le_error hk q D hs he C hc0 a b c

/-- Three disjoint non-neutral terminal groups give six units with one error term. -/
theorem charged_three_tips {k : ℕ} (hu : TripleWeights U) (hk : 0 < k)
    (q : V → ℕ) (D : V → V → ℕ)
    (hs : ∀ i j, D i j = D j i)
    (he : ∀ i j, Even (D i j + q i + q j))
    (A B C : Finset V) (ha : large A) (hb : large B) (hc : large C)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (ha0 : ∀ i ∈ A, ∀ j ∈ A, D i j = 0 ∧ ∀ v, D i v = D j v)
    (hb0 : ∀ i ∈ B, ∀ j ∈ B, D i j = 0 ∧ ∀ v, D i v = D j v)
    (hc0 : ∀ i ∈ C, ∀ j ∈ C, D i j = 0 ∧ ∀ v, D i v = D j v)
    (hna : ¬ ∀ a ∈ A, k ∣ q a) (hnb : ¬ ∀ b ∈ B, k ∣ q b)
    (hnc : ¬ ∀ c ∈ C, k ∣ q c) :
    6 ≤ weigh U (triError k q D) + spare U A + spare U B + spare U C := by
  let NA := A.filter fun v => k ∣ q v
  let NB := B.filter fun v => k ∣ q v
  let NC := C.filter fun v => k ∣ q v
  have hA := terminal_charge hu ha (neutral_filter_strict k q A hna)
  have hB := terminal_charge hu hb (neutral_filter_strict k q B hnb)
  have hC := terminal_charge hu hc (neutral_filter_strict k q C hnc)
  have hle := weigh_le hu
    (tipCharge_three_sum_le_error hk q D hs he A B C hab hac hbc ha0 hb0 hc0)
  change 2 ≤ spare U A + weigh U (tipCharge A NA) at hA
  change 2 ≤ spare U B + weigh U (tipCharge B NB) at hB
  change 2 ≤ spare U C + weigh U (tipCharge C NC) at hC
  change weigh U (tipCharge A NA + tipCharge B NB + tipCharge C NC) ≤
    weigh U (triError k q D) at hle
  rw [map_add, map_add] at hle
  linarith

#print axioms charged_tip
#print axioms charged_tips
#print axioms charged_three_tips

end
end HalfCuts
