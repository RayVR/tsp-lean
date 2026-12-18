import ParityResidual

/-!
# Thresholds for all denominators

A short rounding gap selects a threshold level two units below the rounded target.
The parity of the prices gives the remaining obstruction.
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {U : V → V → V → ℝ}

private theorem ceil_gap_lt {k N : ℕ} (hk : 0 < k) (hN : 0 < N) :
    k * (N ⌈/⌉ k) - N < k := by
  have hle : N ≤ k * (N ⌈/⌉ k) := (ceilDiv_le_iff_le_mul hk).mp le_rfl
  have hM : 0 < N ⌈/⌉ k := by
    by_contra h
    have hz : N ⌈/⌉ k = 0 := by omega
    have := (ceilDiv_le_iff_le_mul hk).mp (show N ⌈/⌉ k ≤ 0 by omega)
    omega
  have hnot : ¬N ≤ k * (N ⌈/⌉ k - 1) := by
    intro h
    have hc := (ceilDiv_le_iff_le_mul hk).mpr h
    omega
  have hmul : k * (N ⌈/⌉ k - 1) + k = k * (N ⌈/⌉ k) := by
    calc
      _ = k * ((N ⌈/⌉ k - 1) + 1) := by ring
      _ = _ := by rw [Nat.sub_add_cancel hM]
  have hsub : N + (k * (N ⌈/⌉ k) - N) = k * (N ⌈/⌉ k) :=
    Nat.add_sub_of_le hle
  omega

/-- The threshold sum is two or more units below the target. -/
theorem threshold_sum_add_two_le (hu : TripleWeights U)
    (hn : 3 ≤ Fintype.card V) {k : ℕ} (hk : 0 < k)
    (q : V → ℕ) (L : Multiset (Finset V))
    (hL : ∀ S ∈ L, S.Nonempty ∧ S ≠ univ)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hbad : objective (fun i j => (armPrice k q (lengthSum L) i j : ℝ)) (used U) <
      (((L.card + ∑ i, q i) ⌈/⌉ k : ℕ) : ℝ))
    (a : ℕ) (ha : a < k) :
    (∑ i, thresholdPrice k q a i) + 2 ≤ (L.card + ∑ i, q i) ⌈/⌉ k := by
  let N := L.card + ∑ i, q i
  let M := N ⌈/⌉ k
  let C := armPrice k q (lengthSum L)
  let p := thresholdPrice k q a
  have hM : 0 < M := by
    have hnonneg := objective_nonneg_of_entries hu.feasible
      (fun i j => Nat.cast_nonneg (α := ℝ) (C i j))
    have : (0 : ℝ) < M := hnonneg.trans_lt hbad
    exact_mod_cast this
  have hN : 0 < N := by
    by_contra hz
    have hz' : N = 0 := by omega
    have hMz : M = 0 := by
      dsimp only [M]
      rw [hz']
      simp
    omega
  have hgap : k * M - N < k := by
    exact ceil_gap_lt hk hN
  have hbase := SubtourFeasible.thresholdPrice_le hu.feasible hk q (lengthSum L) he ha
  have hltR : ((∑ i, p i : ℕ) : ℝ) < M := by
    rw [Nat.cast_sum]
    exact hbase.trans_lt hbad
  have hlt : (∑ i, p i) < M := by exact_mod_cast hltR
  have hne : (∑ i, p i) + 1 ≠ M := by
    intro heq
    by_cases hmix : ∃ i j, p i % 2 ≠ p j % 2
    · have hstrong := SubtourFeasible.thresholdPrice_parity_le hu.feasible hk q
        (lengthSum L) he ha hmix
      have hcontra := hstrong.trans_lt hbad
      have heqR : (∑ i, (p i : ℝ)) + 1 = (M : ℝ) := by exact_mod_cast heq
      linarith
    · push_neg at hmix
      have hcost : objective (fun i j => (C i j : ℝ)) (used U) <
          (∑ i, (p i : ℝ)) + 1 := by
        have heqR : (∑ i, (p i : ℝ)) + 1 = (M : ℝ) := by exact_mod_cast heq
        rw [heqR]
        exact hbad
      obtain ⟨x, hx, hxval⟩ := unit_residual hu hn C (arm_symmetric k L q) p hmix
        (thresholdPrice_pair hk q (lengthSum L) he ha) hcost
      have hfloor := arm_floor hx hk L q hL he
      change (N : ℝ) ≤ k * objective (fun i j => (C i j : ℝ)) x at hfloor
      rw [hxval] at hfloor
      have hfloorN : N ≤ k * ∑ i, p i := by exact_mod_cast hfloor
      have hp : (∑ i, p i) = M - 1 := by omega
      rw [hp] at hfloorN
      have hNle : N ≤ k * M := by
        dsimp only [M]
        exact (ceilDiv_le_iff_le_mul hk).mp le_rfl
      have hgapEq : N + (k * M - N) = k * M := Nat.add_sub_of_le hNle
      have hmul : k * (M - 1) + k = k * M := by
        calc
          _ = k * ((M - 1) + 1) := by ring
          _ = _ := by rw [Nat.sub_add_cancel hM]
      omega
  change (∑ i, p i) + 2 ≤ M
  omega

/-- For a gap of less than three periods, one level is two units below the target. -/
theorem exists_threshold_add_two (hu : TripleWeights U)
    (hn : 3 ≤ Fintype.card V) {k : ℕ} (hk : 0 < k)
    (q : V → ℕ) (L : Multiset (Finset V))
    (hL : ∀ S ∈ L, S.Nonempty ∧ S ≠ univ)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hbad : objective (fun i j => (armPrice k q (lengthSum L) i j : ℝ)) (used U) <
      (((L.card + ∑ i, q i) ⌈/⌉ k : ℕ) : ℝ))
    (hshort : L.card + (k * ((L.card + ∑ i, q i) ⌈/⌉ k) -
      (L.card + ∑ i, q i)) < 3 * k) :
    ∃ a < k, (∑ i, thresholdPrice k q a i) + 2 =
      (L.card + ∑ i, q i) ⌈/⌉ k ∧
      ∀ i j, thresholdPrice k q a i + thresholdPrice k q a j ≤
        2 * armPrice k q (lengthSum L) i j := by
  let M := (L.card + ∑ i, q i) ⌈/⌉ k
  let s := fun a => ∑ i, thresholdPrice k q a i
  have hlevel (a : ℕ) (ha : a < k) : s a + 2 ≤ M :=
    threshold_sum_add_two_le hu hn hk q L hL he hbad a ha
  have hsum : ∑ a ∈ range k, s a = ∑ i, q i := thresholdPrice_sum hk q
  have hex : ∃ a < k, s a + 2 = M := by
    by_contra h
    push_neg at h
    have hzero : 0 < k := hk
    have hM2 : 2 ≤ M := by
      have := hlevel 0 hk
      omega
    by_cases hM3 : 3 ≤ M
    · have hupper (a : ℕ) (ha : a ∈ range k) : s a ≤ M - 3 := by
        have hle := hlevel a (mem_range.mp ha)
        have hne := h a (mem_range.mp ha)
        omega
      have htotal : (∑ a ∈ range k, s a) ≤ ∑ _a ∈ range k, (M - 3) :=
        Finset.sum_le_sum hupper
      rw [hsum] at htotal
      have hconst : (∑ _a ∈ range k, (M - 3)) = k * (M - 3) := by simp
      rw [hconst] at htotal
      have hNle : L.card + ∑ i, q i ≤ k * M := by
        dsimp only [M]
        exact (ceilDiv_le_iff_le_mul hk).mp le_rfl
      have hgapEq : (L.card + ∑ i, q i) +
          (k * M - (L.card + ∑ i, q i)) = k * M := Nat.add_sub_of_le hNle
      have hmul : k * (M - 3) + 3 * k = k * M := by
        calc
          _ = k * ((M - 3) + 3) := by ring
          _ = _ := by rw [Nat.sub_add_cancel hM3]
      change L.card + (k * M - (L.card + ∑ i, q i)) < 3 * k at hshort
      omega
    · have hM : M = 2 := by omega
      have hne := h 0 hk
      have hle := hlevel 0 hk
      omega
  obtain ⟨a, ha, heq⟩ := hex
  exact ⟨a, ha, heq, thresholdPrice_pair hk q (lengthSum L) he ha⟩

/-- A gap shorter than four periods selects a level two or three units below the target. -/
theorem exists_threshold_add_two_or_three (hu : TripleWeights U)
    (hn : 3 ≤ Fintype.card V) {k : ℕ} (hk : 0 < k)
    (q : V → ℕ) (L : Multiset (Finset V))
    (hL : ∀ S ∈ L, S.Nonempty ∧ S ≠ univ)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hbad : objective (fun i j => (armPrice k q (lengthSum L) i j : ℝ)) (used U) <
      (((L.card + ∑ i, q i) ⌈/⌉ k : ℕ) : ℝ))
    (hshort : L.card + (k * ((L.card + ∑ i, q i) ⌈/⌉ k) -
      (L.card + ∑ i, q i)) < 4 * k) :
    ∃ a < k, ((∑ i, thresholdPrice k q a i) + 2 =
        (L.card + ∑ i, q i) ⌈/⌉ k ∨
      (∑ i, thresholdPrice k q a i) + 3 =
        (L.card + ∑ i, q i) ⌈/⌉ k) ∧
      ∀ i j, thresholdPrice k q a i + thresholdPrice k q a j ≤
        2 * armPrice k q (lengthSum L) i j := by
  let M := (L.card + ∑ i, q i) ⌈/⌉ k
  let s := fun a => ∑ i, thresholdPrice k q a i
  have hlevel (a : ℕ) (ha : a < k) : s a + 2 ≤ M :=
    threshold_sum_add_two_le hu hn hk q L hL he hbad a ha
  have hsum : ∑ a ∈ range k, s a = ∑ i, q i := thresholdPrice_sum hk q
  have hex : ∃ a < k, s a + 2 = M ∨ s a + 3 = M := by
    by_contra h
    push_neg at h
    have hM2 : 2 ≤ M := by
      have := hlevel 0 hk
      omega
    by_cases hM4 : 4 ≤ M
    · have hupper (a : ℕ) (ha : a ∈ range k) : s a ≤ M - 4 := by
        have hle := hlevel a (mem_range.mp ha)
        have hne2 := (h a (mem_range.mp ha)).1
        have hne3 := (h a (mem_range.mp ha)).2
        omega
      have htotal : (∑ a ∈ range k, s a) ≤ ∑ _a ∈ range k, (M - 4) :=
        Finset.sum_le_sum hupper
      rw [hsum] at htotal
      have hconst : (∑ _a ∈ range k, (M - 4)) = k * (M - 4) := by simp
      rw [hconst] at htotal
      have hNle : L.card + ∑ i, q i ≤ k * M := by
        dsimp only [M]
        exact (ceilDiv_le_iff_le_mul hk).mp le_rfl
      have hgapEq : (L.card + ∑ i, q i) +
          (k * M - (L.card + ∑ i, q i)) = k * M := Nat.add_sub_of_le hNle
      have hmul : k * (M - 4) + 4 * k = k * M := by
        calc
          _ = k * ((M - 4) + 4) := by ring
          _ = _ := by rw [Nat.sub_add_cancel hM4]
      change L.card + (k * M - (L.card + ∑ i, q i)) < 4 * k at hshort
      omega
    · have hle := hlevel 0 hk
      have hne2 := (h 0 hk).1
      have hne3 := (h 0 hk).2
      omega
  obtain ⟨a, ha, heq⟩ := hex
  exact ⟨a, ha, heq, thresholdPrice_pair hk q (lengthSum L) he ha⟩

/-- Each admissible price vector two below the rounded target has common parity.
The residual problem then has integer costs. -/
theorem TripleWeights.price_residual (hu : TripleWeights U)
    (hn : 3 ≤ Fintype.card V) {k : ℕ} (hk : 0 < k)
    (q : V → ℕ) (L : Multiset (Finset V))
    (hL : ∀ S ∈ L, S.Nonempty ∧ S ≠ univ)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hbad : objective (fun i j => (armPrice k q (lengthSum L) i j : ℝ)) (used U) <
      (((L.card + ∑ i, q i) ⌈/⌉ k : ℕ) : ℝ))
    (p : V → ℕ)
    (hprice : ∀ i j, p i + p j ≤ 2 * armPrice k q (lengthSum L) i j)
    (heq : (∑ i, p i) + 2 = (L.card + ∑ i, q i) ⌈/⌉ k) :
    (∀ i j, p i % 2 = p j % 2) ∧
      (let f := parityResidual (armPrice k q (lengthSum L)) p
       objective (fun i j => (f i j : ℝ)) (used U) < 2 ∧
         ∀ x, SubtourFeasible x → 1 < objective (fun i j => (f i j : ℝ)) x) := by
  apply HalfCuts.TripleWeights.common_parity_residual hu hn _ (arm_symmetric k L q) p hprice
  · rw [← heq] at hbad
    simpa only [Nat.cast_add,Nat.cast_sum,Nat.cast_ofNat] using hbad
  intro x hx
  have hstrict : k * ((∑ i, p i) + 1) < L.card + ∑ i, q i := by
    by_contra! h
    have hh := (ceilDiv_le_iff_le_mul hk).mpr h
    omega
  have hlt := lt_of_lt_of_le (Nat.cast_lt.mpr hstrict) (arm_floor hx hk L q hL he)
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_sum,Nat.cast_one] at hlt
  exact lt_of_mul_lt_mul_left hlt (by positivity)

/-- A gap shorter than three periods leaves only common parity at the selected level. -/
theorem TripleWeights.threshold_residual (hu : TripleWeights U)
    (hn : 3 ≤ Fintype.card V) {k : ℕ} (hk : 0 < k)
    (q : V → ℕ) (L : Multiset (Finset V))
    (hL : ∀ S ∈ L, S.Nonempty ∧ S ≠ univ)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hbad : objective (fun i j => (armPrice k q (lengthSum L) i j : ℝ)) (used U) <
      (((L.card + ∑ i, q i) ⌈/⌉ k : ℕ) : ℝ))
    (hshort : L.card + (k * ((L.card + ∑ i, q i) ⌈/⌉ k) -
      (L.card + ∑ i, q i)) < 3 * k) :
    ∃ a < k, (∑ i, thresholdPrice k q a i) + 2 =
      (L.card + ∑ i, q i) ⌈/⌉ k ∧
      (let p := thresholdPrice k q a
       let f := parityResidual (armPrice k q (lengthSum L)) p
       (∀ i j, p i % 2 = p j % 2) ∧
         objective (fun i j => (f i j : ℝ)) (used U) < 2 ∧
         ∀ x, SubtourFeasible x → 1 < objective (fun i j => (f i j : ℝ)) x) := by
  obtain ⟨a,ha,heq,hprice⟩ := exists_threshold_add_two hu hn hk q L hL he hbad hshort
  exact ⟨a,ha,heq,HalfCuts.TripleWeights.price_residual hu hn hk q L hL he hbad _ hprice heq⟩

#print axioms threshold_sum_add_two_le
#print axioms exists_threshold_add_two
#print axioms exists_threshold_add_two_or_three
#print axioms TripleWeights.price_residual
#print axioms TripleWeights.threshold_residual

end
end HalfCuts
