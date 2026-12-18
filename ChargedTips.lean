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
    (q : V → ℕ) (D : V → V → ℕ)
    (hs : ∀ i j, D i j = D j i)
    (he : ∀ i j, Even (D i j + q i + q j))
    (A : Finset V)
    (ha0 : ∀ i ∈ A, ∀ j ∈ A, D i j = 0 ∧ ∀ v, D i v = D j v)
    {a b c : V} (ha : a ∈ A) (hb : b ∈ A)
    (ht : triError 3 q D a b c < 1) :
    3 ∣ q a ∧ 3 ∣ q b := by
  have hab := ha0 a ha b hb
  have hba := ha0 b hb a ha
  constructor
  · exact zero_dist_neutral he ht (by rw [hab.1, hab.2 c, zero_add])
  · have ht' : triError 3 q D b a c < 1 := by
      rw [triError_left hs q 3 a b c]
      exact ht
    exact zero_dist_neutral he ht' (by rw [hba.1, hba.2 c, zero_add])

omit [Fintype V] [DecidableEq V] in
private theorem two_neutral_error
    (q : V → ℕ) (D : V → V → ℕ)
    (he : ∀ i j, Even (D i j + q i + q j))
    (A : Finset V)
    (ha0 : ∀ i ∈ A, ∀ j ∈ A, D i j = 0 ∧ ∀ v, D i v = D j v)
    {a b c : V} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hna : 3 ∣ q a) (hnb : 3 ∣ q b) (hnc : ¬ 3 ∣ q c) :
    2 ≤ triError 3 q D a b c := by
  have hac : D a c = 0 := (ha0 a ha c hc).1
  have hbc : D b c = 0 := (ha0 b hb c hc).1
  have hnae : ¬ 3 ∣ D a c + q a + q c := by
    rw [hac]
    omega
  have hnbe : ¬ 3 ∣ D b c + q b + q c := by
    rw [hbc]
    omega
  have hea := edge_error he hnae
  have heb := edge_error he hnbe
  have hsum : (4 : ℝ) ≤ armError 3 q D a b + armError 3 q D a c +
      armError 3 q D b c := by
    exact_mod_cast (show 4 ≤ armError 3 q D a b + armError 3 q D a c +
      armError 3 q D b c by omega)
  unfold triError
  linarith

omit [Fintype V] in
private theorem tipCharge_le_error
    (q : V → ℕ) (D : V → V → ℕ)
    (hs : ∀ i j, D i j = D j i)
    (he : ∀ i j, Even (D i j + q i + q j))
    (A : Finset V)
    (ha0 : ∀ i ∈ A, ∀ j ∈ A, D i j = 0 ∧ ∀ v, D i v = D j v)
    (a b c : V) :
    tipCharge A (A.filter fun v => 3 ∣ q v) a b c ≤ triError 3 q D a b c := by
  let N := A.filter fun v => 3 ∣ q v
  change tipCharge A N a b c ≤ _
  unfold tipCharge
  split_ifs with htwo hone
  · obtain ⟨ha, hb, hc⟩ := hits_all.mp htwo.1
    have hN : hits N a b c = 2 := htwo.2
    by_cases hna : 3 ∣ q a
    · by_cases hnb : 3 ∣ q b
      · have hnc : ¬ 3 ∣ q c := by
          intro hnc
          simp [N, hits, ha, hb, hc, hna, hnb, hnc] at hN
        exact two_neutral_error q D he A ha0 ha hb hc hna hnb hnc
      · have hnc : 3 ∣ q c := by
          by_contra hnc
          simp [N, hits, ha, hb, hc, hna, hnb, hnc] at hN
        have h := two_neutral_error q D he A ha0 ha hc hb hna hnc hnb
        rw [triError_right hs q 3 a b c] at h
        exact h
    · by_cases hnb : 3 ∣ q b
      · have hnc : 3 ∣ q c := by
          by_contra hnc
          simp [N, hits, ha, hb, hc, hna, hnb, hnc] at hN
        have h := two_neutral_error q D he A ha0 hb hc ha hnb hnc hna
        rw [triError_right hs q 3 b a c, triError_left hs q 3 a b c] at h
        exact h
      · by_cases hnc : 3 ∣ q c
        · simp [N, hits, ha, hb, hc, hna, hnb, hnc] at hN
        · simp [N, hits, ha, hb, hc, hna, hnb, hnc] at hN
  · by_contra herror
    have ht : triError 3 q D a b c < 1 := lt_of_not_ge herror
    have hA : 2 ≤ hits A a b c := hone.1
    have hN : hits N a b c < 2 := hone.2
    have hpairs : (a ∈ A ∧ b ∈ A) ∨ (a ∈ A ∧ c ∈ A) ∨ (b ∈ A ∧ c ∈ A) := by
      by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> by_cases hc : c ∈ A <;>
        simp_all [hits]
    rcases hpairs with hab | hac | hbc
    · obtain ⟨hna, hnb⟩ := neutral_pair q D hs he A ha0 hab.1 hab.2 ht
      have hnaN : a ∈ N := by simp [N, hab.1, hna]
      have hnbN : b ∈ N := by simp [N, hab.2, hnb]
      simp [hits, hnaN, hnbN] at hN
    · have ht' : triError 3 q D a c b < 1 := by
        rw [triError_right hs q 3 a b c]
        exact ht
      obtain ⟨hna, hnc⟩ := neutral_pair q D hs he A ha0 hac.1 hac.2 ht'
      have hnaN : a ∈ N := by simp [N, hac.1, hna]
      have hncN : c ∈ N := by simp [N, hac.2, hnc]
      simp [hits, hnaN, hncN] at hN
      omega
    · have ht' : triError 3 q D b c a < 1 := by
        rw [triError_right hs q 3 b a c, triError_left hs q 3 a b c]
        exact ht
      obtain ⟨hnb, hnc⟩ := neutral_pair q D hs he A ha0 hbc.1 hbc.2 ht'
      have hnbN : b ∈ N := by simp [N, hbc.1, hnb]
      have hncN : c ∈ N := by simp [N, hbc.2, hnc]
      simp [hits, hnbN, hncN] at hN
      omega
  · exact triError_nonneg 3 q D a b c

omit [Fintype V] [DecidableEq V] in
private theorem neutral_filter_strict
    (q : V → ℕ) (A : Finset V) (hna : ¬ ∀ a ∈ A, 3 ∣ q a) :
    A.filter (fun v => 3 ∣ q v) ⊂ A := by
  rw [ssubset_iff_subset_ne]
  refine ⟨filter_subset _ _, ?_⟩
  intro heq
  apply hna
  intro a ha
  have : a ∈ A.filter fun v => 3 ∣ q v := by simpa [heq] using ha
  exact (mem_filter.mp this).2

omit [Fintype V] in
private theorem tipCharge_sum_le_error
    (q : V → ℕ) (D : V → V → ℕ)
    (hs : ∀ i j, D i j = D j i)
    (he : ∀ i j, Even (D i j + q i + q j))
    (A B : Finset V) (hd : Disjoint A B)
    (ha0 : ∀ i ∈ A, ∀ j ∈ A, D i j = 0 ∧ ∀ v, D i v = D j v)
    (hb0 : ∀ i ∈ B, ∀ j ∈ B, D i j = 0 ∧ ∀ v, D i v = D j v)
    (a b c : V) :
    tipCharge A (A.filter fun v => 3 ∣ q v) a b c +
      tipCharge B (B.filter fun v => 3 ∣ q v) a b c ≤ triError 3 q D a b c := by
  have hdis := hits_disjoint hd a b c
  by_cases hA : 2 ≤ hits A a b c
  · have hB : ¬ 2 ≤ hits B a b c := by omega
    have hB3 : hits B a b c ≠ 3 := by omega
    have hz : tipCharge B (B.filter fun v => 3 ∣ q v) a b c = 0 := by
      simp [tipCharge, hB, hB3]
    rw [hz, add_zero]
    exact tipCharge_le_error q D hs he A ha0 a b c
  · have hz : tipCharge A (A.filter fun v => 3 ∣ q v) a b c = 0 := by
      have hA3 : hits A a b c ≠ 3 := by omega
      simp [tipCharge, hA, hA3]
    rw [hz, zero_add]
    exact tipCharge_le_error q D hs he B hb0 a b c

/-- A non-neutral terminal group gives two units of triangle error and spare value. -/
theorem charged_tip (hu : TripleWeights U)
    (q : V → ℕ) (D : V → V → ℕ)
    (hs : ∀ i j, D i j = D j i)
    (he : ∀ i j, Even (D i j + q i + q j))
    (A : Finset V) (ha : large A)
    (ha0 : ∀ i ∈ A, ∀ j ∈ A, D i j = 0 ∧ ∀ v, D i v = D j v)
    (hna : ¬ ∀ a ∈ A, 3 ∣ q a) :
    2 ≤ weigh U (triError 3 q D) + spare U A := by
  let N := A.filter fun v => 3 ∣ q v
  have hcharge := terminal_charge hu ha (neutral_filter_strict q A hna)
  have hle := weigh_le hu (tipCharge_le_error q D hs he A ha0)
  change 2 ≤ spare U A + weigh U (tipCharge A N) at hcharge
  change weigh U (tipCharge A N) ≤ weigh U (triError 3 q D) at hle
  linarith

/-- Two disjoint non-neutral terminal groups give four units without duplicate error. -/
theorem charged_tips (hu : TripleWeights U)
    (q : V → ℕ) (D : V → V → ℕ)
    (hs : ∀ i j, D i j = D j i)
    (he : ∀ i j, Even (D i j + q i + q j))
    (A B : Finset V) (ha : large A) (hb : large B) (hd : Disjoint A B)
    (ha0 : ∀ i ∈ A, ∀ j ∈ A, D i j = 0 ∧ ∀ v, D i v = D j v)
    (hb0 : ∀ i ∈ B, ∀ j ∈ B, D i j = 0 ∧ ∀ v, D i v = D j v)
    (hna : ¬ ∀ a ∈ A, 3 ∣ q a) (hnb : ¬ ∀ b ∈ B, 3 ∣ q b) :
    4 ≤ weigh U (triError 3 q D) + spare U A + spare U B := by
  let NA := A.filter fun v => 3 ∣ q v
  let NB := B.filter fun v => 3 ∣ q v
  have hA := terminal_charge hu ha (neutral_filter_strict q A hna)
  have hB := terminal_charge hu hb (neutral_filter_strict q B hnb)
  have hle := weigh_le hu (tipCharge_sum_le_error q D hs he A B hd ha0 hb0)
  change 2 ≤ spare U A + weigh U (tipCharge A NA) at hA
  change 2 ≤ spare U B + weigh U (tipCharge B NB) at hB
  change weigh U (tipCharge A NA + tipCharge B NB) ≤ weigh U (triError 3 q D) at hle
  rw [map_add] at hle
  linarith

#print axioms charged_tip
#print axioms charged_tips

end
end HalfCuts
