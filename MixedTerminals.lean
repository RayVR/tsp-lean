import TerminalChargeBound
import ChargedTips

/-!
# Mixed terminal residues

Neutral terminal shores pay a full period. Non-neutral terminal shores pay through
their leaf residues and the triangle error.
-/

namespace HalfCuts

open Finset FractionalCuts CutObjectives

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {U : V → V → V → ℝ}

/-- The number of terminal shores that contain a non-neutral label. -/
def nonneutralTipCount (k : ℕ) (q : V → ℕ) (A B C : Finset V) : ℕ :=
  (if ∀ i ∈ A, k ∣ q i then 0 else 1) +
    (if ∀ i ∈ B, k ∣ q i then 0 else 1) +
      if ∀ i ∈ C, k ∣ q i then 0 else 1

private theorem mixed_tip_assignment {A B C : Finset V} {k : ℕ} (q : V → ℕ)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (i j l : V) (u v w : ℕ)
    (hleg : ∀ S ∈ ({A, B, C} : Finset (Finset V)),
      (i ∈ S → j ∉ S → l ∉ S → 0 < u) ∧
      (j ∈ S → i ∉ S → l ∉ S → 0 < v) ∧
      (l ∈ S → i ∉ S → j ∉ S → 0 < w)) :
    ((residueCharge k (q i) + residueCharge k (q j) +
        residueCharge k (q l) : ℕ) : ℝ) +
        (k : ℝ) *
          ((if ∀ a ∈ A, k ∣ q a then sends A i j l else 0) +
            (if ∀ b ∈ B, k ∣ q b then sends B i j l else 0) +
              if ∀ c ∈ C, k ∣ q c then sends C i j l else 0) ≤
      ((legCharge k u (q i) + legCharge k v (q j) +
        legCharge k w (q l) : ℕ) : ℝ) := by
  let neutral (S : Finset V) := ∀ x ∈ S, k ∣ q x
  let mark (x y z : V) : ℕ :=
    (if neutral A ∧ x ∈ A ∧ y ∉ A ∧ z ∉ A then 1 else 0) +
    (if neutral B ∧ x ∈ B ∧ y ∉ B ∧ z ∉ B then 1 else 0) +
      if neutral C ∧ x ∈ C ∧ y ∉ C ∧ z ∉ C then 1 else 0
  have hmark (x y z : V) : mark x y z ≤ 1 := by
    by_cases h₁ : neutral A ∧ x ∈ A ∧ y ∉ A ∧ z ∉ A
    · have hnB : ¬(neutral B ∧ x ∈ B ∧ y ∉ B ∧ z ∉ B) := fun h =>
        Finset.disjoint_left.mp hab h₁.2.1 h.2.1
      have hnC : ¬(neutral C ∧ x ∈ C ∧ y ∉ C ∧ z ∉ C) := fun h =>
        Finset.disjoint_left.mp hac h₁.2.1 h.2.1
      simp [mark, h₁, hnB, hnC]
    · by_cases h₂ : neutral B ∧ x ∈ B ∧ y ∉ B ∧ z ∉ B
      · have hnC : ¬(neutral C ∧ x ∈ C ∧ y ∉ C ∧ z ∉ C) := fun h =>
          Finset.disjoint_left.mp hbc h₂.2.1 h.2.1
        simp [mark, h₁, h₂, hnC]
      · by_cases h₃ : neutral C ∧ x ∈ C ∧ y ∉ C ∧ z ∉ C
        · simp [mark, h₁, h₂, h₃]
        · simp [mark, h₁, h₂, h₃]
  have pay (x y z : V) (a : ℕ)
      (hA : x ∈ A → y ∉ A → z ∉ A → 0 < a)
      (hB : x ∈ B → y ∉ B → z ∉ B → 0 < a)
      (hC : x ∈ C → y ∉ C → z ∉ C → 0 < a) :
      residueCharge k (q x) + k * mark x y z ≤ legCharge k a (q x) := by
    by_cases hd : k ∣ q x
    · by_cases hm : mark x y z = 0
      · simp [legCharge, residueCharge, hd, hm]
      · have hmone : mark x y z = 1 := by
          have := hmark x y z
          omega
        have hpos : 0 < a := by
          by_cases h₁ : neutral A ∧ x ∈ A ∧ y ∉ A ∧ z ∉ A
          · exact hA h₁.2.1 h₁.2.2.1 h₁.2.2.2
          by_cases h₂ : neutral B ∧ x ∈ B ∧ y ∉ B ∧ z ∉ B
          · exact hB h₂.2.1 h₂.2.2.1 h₂.2.2.2
          by_cases h₃ : neutral C ∧ x ∈ C ∧ y ∉ C ∧ z ∉ C
          · exact hC h₃.2.1 h₃.2.2.1 h₃.2.2.2
          simp [mark, h₁, h₂, h₃] at hm
        simp [legCharge, residueCharge, hd, hpos, hmone]
    · have hm : mark x y z = 0 := by
        by_cases h₁ : neutral A ∧ x ∈ A ∧ y ∉ A ∧ z ∉ A
        · exact (hd (h₁.1 x h₁.2.1)).elim
        by_cases h₂ : neutral B ∧ x ∈ B ∧ y ∉ B ∧ z ∉ B
        · exact (hd (h₂.1 x h₂.2.1)).elim
        by_cases h₃ : neutral C ∧ x ∈ C ∧ y ∉ C ∧ z ∉ C
        · exact (hd (h₃.1 x h₃.2.1)).elim
        simp [mark, h₁, h₂, h₃]
      simp [legCharge, residueCharge, hd, hm]
  have hiA := (hleg A (by simp)).1
  have hiB := (hleg B (by simp)).1
  have hiC := (hleg C (by simp)).1
  have hjA := (hleg A (by simp)).2.1
  have hjB := (hleg B (by simp)).2.1
  have hjC := (hleg C (by simp)).2.1
  have hlA := (hleg A (by simp)).2.2
  have hlB := (hleg B (by simp)).2.2
  have hlC := (hleg C (by simp)).2.2
  have hpi := pay i j l u hiA hiB hiC
  have hpj := pay j i l v hjA hjB hjC
  have hpl := pay l i j w hlA hlB hlC
  have hsends (S : Finset V) :
      sends S i j l =
        (if i ∈ S ∧ j ∉ S ∧ l ∉ S then 1 else 0) +
        (if j ∈ S ∧ i ∉ S ∧ l ∉ S then 1 else 0) +
        (if l ∈ S ∧ i ∉ S ∧ j ∉ S then 1 else 0) := by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> by_cases hl : l ∈ S <;>
      simp [sends, hits, hi, hj, hl]
  have hsendSum :
      (if neutral A then sends A i j l else 0) +
          (if neutral B then sends B i j l else 0) +
            (if neutral C then sends C i j l else 0) =
        ((mark i j l + mark j i l + mark l i j : ℕ) : ℝ) := by
    rw [hsends A, hsends B, hsends C]
    unfold mark
    by_cases hnA : neutral A <;> by_cases hnB : neutral B <;>
      by_cases hnC : neutral C <;> simp [hnA, hnB, hnC]
    all_goals ring
  have hnat :
      residueCharge k (q i) + residueCharge k (q j) + residueCharge k (q l) +
          k * (mark i j l + mark j i l + mark l i j) ≤
        legCharge k u (q i) + legCharge k v (q j) + legCharge k w (q l) := by
    calc
      _ = (residueCharge k (q i) + k * mark i j l) +
          (residueCharge k (q j) + k * mark j i l) +
          (residueCharge k (q l) + k * mark l i j) := by ring
      _ ≤ _ := Nat.add_le_add (Nat.add_le_add hpi hpj) hpl
  change _ + (k : ℝ) *
      ((if neutral A then sends A i j l else 0) +
        (if neutral B then sends B i j l else 0) +
          if neutral C then sends C i j l else 0) ≤ _
  rw [hsendSum]
  exact_mod_cast hnat

/-- Three terminal shores pay their residues and each neutral terminal pays two periods. -/
theorem three_mixed_terminal_residue (hu : TripleWeights U)
    {k : ℕ} (hk : 2 ≤ k) (q : V → ℕ) (L : Multiset (Finset V))
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    {A B C : Finset V} {R : Multiset (Finset V)}
    (ha : large A) (hb : large B) (hc : large C)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (hr : ∀ S ∈ R, large S) (hm : L.card = R.card + 3)
    (hD : ∀ i j, lengthSum L i j =
      across A i j + across B i j + across C i j + lengthSum R i j) :
    3 * (∑ i, (residueCharge k (q i) : ℝ)) +
        2 * k * (3 - nonneutralTipCount k q A B C) ≤
      4 * (L.card : ℝ) + ((k : ℝ) + 1) *
        (weigh U (triError k q (lengthSum L)) + totalSpare U L) := by
  let D := lengthSum L
  let r := fun i => residueCharge k (q i)
  let H := fun a b c => ((r a + r b + r c : ℕ) : ℝ)
  let G :=
    (if ∀ a ∈ A, k ∣ q a then sends A else 0) +
    (if ∀ b ∈ B, k ∣ q b then sends B else 0) +
      if ∀ c ∈ C, k ∣ q c then sends C else 0
  let P := fun a b c => (D a b : ℝ) + D a c + D b c
  have hl (S : Finset V) (hS : S ∈ ({A, B, C} : Finset (Finset V))) :
      ∀ i j l, i ∈ S → j ∉ S → l ∉ S → 0 < legLen L i j l := by
    obtain ⟨ha', hb', hc'⟩ := terminal_leg hD
    simp only [mem_insert, mem_singleton] at hS
    rcases hS with rfl | rfl | rfl
    · exact fun i j l hi hj hl' => by
        unfold legLen
        have := ha' i j l hi hj hl'
        omega
    · exact fun i j l hi hj hl' => by
        unfold legLen
        have := hb' i j l hi hj hl'
        omega
    · exact fun i j l hi hj hl' => by
        unfold legLen
        have := hc' i j l hi hj hl'
        omega
  have hpay : weigh U (H + (k : ℝ) • G) ≤
      weigh U (((1 : ℝ) / 2) • P + ((k : ℝ) + 1) • triError k q D) := by
    refine weigh_le hu fun i j l => ?_
    simp only [H, G, P, D, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_div,
      inv_mul_eq_div, Pi.zero_apply, ite_apply]
    refine le_trans (mixed_tip_assignment q hab hac hbc i j l
      (legLen L i j l) (legLen L j i l) (legLen L l i j) ?_)
      (triangle_charge hk q L he i j l)
    exact fun S hS => ⟨hl S hS i j l, hl S hS j i l, hl S hS l i j⟩
  have hP : weigh U P = 3 * objective (fun i j => (D i j : ℝ)) (used U) :=
    weigh_perimeter hu (fun i j => (D i j : ℝ))
  have hH : weigh U H = 3 * ∑ i, (r i : ℝ) := by
    have heq : (fun a b c => (((r a + r b : ℕ) : ℝ) + (r a + r c : ℕ) +
        (r b + r c : ℕ))) = (2 : ℝ) • H := by
      funext a b c
      simp only [Pi.smul_apply, smul_eq_mul, H]
      push_cast
      ring
    have hw := weigh_perimeter hu (fun a b => ((r a + r b : ℕ) : ℝ))
    rw [heq, map_smul, smul_eq_mul, objective_ends hu.feasible] at hw
    linarith
  simp only [map_add, map_smul, smul_eq_mul, hH, hP] at hpay
  have hsends := terminal_sends hu ha hb hc hr hm hD
  have hsa := sends_lower hu ha
  have hsb := sends_lower hu hb
  have hsc := sends_lower hu hc
  have spa := spare_nonneg hu ha
  have spb := spare_nonneg hu hb
  have spc := spare_nonneg hu hc
  have hG : 2 * (3 - nonneutralTipCount k q A B C : ℕ) ≤
      weigh U G + totalSpare U L := by
    by_cases hA : ∀ a ∈ A, k ∣ q a
    · by_cases hB : ∀ b ∈ B, k ∣ q b
      · by_cases hC : ∀ c ∈ C, k ∣ q c
        · simp only [nonneutralTipCount, if_pos hA, if_pos hB, if_pos hC,
            Nat.cast_ofNat, Nat.cast_sub, G, map_add]
          norm_num
          exact hsends.2
        · simp only [nonneutralTipCount, if_pos hA, if_pos hB, if_neg hC,
            G, map_add, map_zero, add_zero]
          norm_num
          linarith [hsends.1, hsa, hsb, spc]
      · by_cases hC : ∀ c ∈ C, k ∣ q c
        · simp only [nonneutralTipCount, if_pos hA, if_neg hB, if_pos hC,
            G, map_add, map_zero, add_zero]
          norm_num
          linarith [hsends.1, hsa, hsc, spb]
        · simp only [nonneutralTipCount, if_pos hA, if_neg hB, if_neg hC,
            G, map_add, map_zero, add_zero]
          norm_num
          linarith [hsends.1, hsa, spb, spc]
    · by_cases hB : ∀ b ∈ B, k ∣ q b
      · by_cases hC : ∀ c ∈ C, k ∣ q c
        · simp only [nonneutralTipCount, if_neg hA, if_pos hB, if_pos hC,
            G, map_add, map_zero, zero_add]
          norm_num
          linarith [hsends.1, hsb, hsc, spa]
        · simp only [nonneutralTipCount, if_neg hA, if_pos hB, if_neg hC,
            G, map_add, map_zero, zero_add, add_zero]
          norm_num
          linarith [hsends.1, hsb, spa, spc]
      · by_cases hC : ∀ c ∈ C, k ∣ q c
        · simp only [nonneutralTipCount, if_neg hA, if_neg hB, if_pos hC,
            G, map_add, map_zero, zero_add]
          norm_num
          linarith [hsends.1, hsc, spa, spb]
        · simp [nonneutralTipCount, hA, hB, hC, G]
          linarith [hsends.1, spa, spb, spc]
  have hnn : 0 ≤ totalSpare U L := by
    linarith [hsends.1, spa, spb, spc]
  dsimp only [r, D] at hpay
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkG := mul_le_mul_of_nonneg_left hG hk0
  push_cast at hG hkG
  have hb : nonneutralTipCount k q A B C ≤ 3 := by
    unfold nonneutralTipCount
    split_ifs <;> omega
  have hcast : ((3 - nonneutralTipCount k q A B C : ℕ) : ℝ) =
      3 - (nonneutralTipCount k q A B C : ℝ) := by
    rw [Nat.cast_sub hb]
    norm_num
  rw [← hcast]
  linarith only [hpay, totalSpare_price hu L, hnn, hkG]

/-- Non-neutral terminal shores require two units of error and spare each. -/
theorem mixed_terminal_defect (hu : TripleWeights U)
    {k : ℕ} (hk : 2 ≤ k) (q : V → ℕ) (L : Multiset (Finset V))
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    {A B C : Finset V} {R : Multiset (Finset V)}
    (ha : large A) (hb : large B) (hc : large C)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (hr : ∀ S ∈ R, large S) (hm : L.card = R.card + 3)
    (hD : ∀ i j, lengthSum L i j =
      across A i j + across B i j + across C i j + lengthSum R i j)
    (ha0 : ∀ i ∈ A, ∀ j ∈ A,
      lengthSum L i j = 0 ∧ ∀ v, lengthSum L i v = lengthSum L j v)
    (hb0 : ∀ i ∈ B, ∀ j ∈ B,
      lengthSum L i j = 0 ∧ ∀ v, lengthSum L i v = lengthSum L j v)
    (hc0 : ∀ i ∈ C, ∀ j ∈ C,
      lengthSum L i j = 0 ∧ ∀ v, lengthSum L i v = lengthSum L j v) :
    2 * (nonneutralTipCount k q A B C : ℝ) ≤
      weigh U (triError k q (lengthSum L)) + totalSpare U L := by
  have hsends := terminal_sends hu ha hb hc hr hm hD
  have spa := spare_nonneg hu ha
  have spb := spare_nonneg hu hb
  have spc := spare_nonneg hu hc
  have hsym (i j : V) : lengthSum L i j = lengthSum L j i := length_symm L i j
  have hk0 : 0 < k := by omega
  have htot : 0 ≤ totalSpare U L := by linarith [hsends.1, spa, spb, spc]
  have herr := error_nonneg hu k q (lengthSum L)
  by_cases hA : ∀ a ∈ A, k ∣ q a
  · by_cases hB : ∀ b ∈ B, k ∣ q b
    · by_cases hC : ∀ c ∈ C, k ∣ q c
      · have hcount : nonneutralTipCount k q A B C = 0 := by
          unfold nonneutralTipCount
          rw [if_pos hA, if_pos hB, if_pos hC]
        rw [hcount]
        norm_num
        linarith
      · have ht := charged_tip hu hk0 q (lengthSum L) hsym he C hc hc0 hC
        have hcount : nonneutralTipCount k q A B C = 1 := by
          unfold nonneutralTipCount
          rw [if_pos hA, if_pos hB, if_neg hC]
        rw [hcount]
        norm_num
        linarith [ht, hsends.1, spa, spb, spc]
    · by_cases hC : ∀ c ∈ C, k ∣ q c
      · have ht := charged_tip hu hk0 q (lengthSum L) hsym he B hb hb0 hB
        have hcount : nonneutralTipCount k q A B C = 1 := by
          unfold nonneutralTipCount
          rw [if_pos hA, if_neg hB, if_pos hC]
        rw [hcount]
        norm_num
        linarith [ht, hsends.1, spa, spb, spc]
      · have ht := charged_tips hu hk0 q (lengthSum L) hsym he B C hb hc hbc
          hb0 hc0 hB hC
        have hcount : nonneutralTipCount k q A B C = 2 := by
          unfold nonneutralTipCount
          rw [if_pos hA, if_neg hB, if_neg hC]
        rw [hcount]
        norm_num
        linarith [ht, hsends.1, spa, spb, spc]
  · by_cases hB : ∀ b ∈ B, k ∣ q b
    · by_cases hC : ∀ c ∈ C, k ∣ q c
      · have ht := charged_tip hu hk0 q (lengthSum L) hsym he A ha ha0 hA
        have hcount : nonneutralTipCount k q A B C = 1 := by
          unfold nonneutralTipCount
          rw [if_neg hA, if_pos hB, if_pos hC]
        rw [hcount]
        norm_num
        linarith [ht, hsends.1, spa, spb, spc]
      · have ht := charged_tips hu hk0 q (lengthSum L) hsym he A C ha hc hac
          ha0 hc0 hA hC
        have hcount : nonneutralTipCount k q A B C = 2 := by
          unfold nonneutralTipCount
          rw [if_neg hA, if_pos hB, if_neg hC]
        rw [hcount]
        norm_num
        linarith [ht, hsends.1, spa, spb, spc]
    · by_cases hC : ∀ c ∈ C, k ∣ q c
      · have ht := charged_tips hu hk0 q (lengthSum L) hsym he A B ha hb hab
          ha0 hb0 hA hB
        have hcount : nonneutralTipCount k q A B C = 2 := by
          unfold nonneutralTipCount
          rw [if_neg hA, if_neg hB, if_pos hC]
        rw [hcount]
        norm_num
        linarith [ht, hsends.1, spa, spb, spc]
      · have ht := charged_three_tips hu hk0 q (lengthSum L) hsym he A B C
          ha hb hc hab hac hbc ha0 hb0 hc0 hA hB hC
        have hcount : nonneutralTipCount k q A B C = 3 := by
          unfold nonneutralTipCount
          rw [if_neg hA, if_neg hB, if_neg hC]
        rw [hcount]
        norm_num
        linarith [ht, hsends.1, spa, spb, spc]

#print axioms three_mixed_terminal_residue
#print axioms mixed_terminal_defect

end

end HalfCuts
