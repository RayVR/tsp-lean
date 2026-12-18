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

/-- The remaining obstruction depends on the parity of the prices. -/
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
       let C := armPrice k q (lengthSum L)
       let f := parityResidual C p
       let A := oddPriceSet p
       ((∃ i j, p i % 2 ≠ p j % 2) ∧ 2 ≤ A.card ∧ 2 ≤ Aᶜ.card ∧
          (∃ x, SubtourFeasible x ∧ objective (fun i j => (f i j : ℝ)) x = 0 ∧
            ∀ i j, 0 < f i j → x i j = 0) ∧
          (∀ x, SubtourFeasible x → objective (fun i j => (f i j : ℝ)) x = 0 →
            2 < cutWeight x A)) ∨
        ((∀ i j, p i % 2 = p j % 2) ∧
          objective (fun i j => (f i j : ℝ)) (used U) < 2 ∧
          ∀ x, SubtourFeasible x → 1 < objective (fun i j => (f i j : ℝ)) x)) := by
  obtain ⟨a, ha, heq, hprice⟩ := exists_threshold_add_two hu hn hk q L hL he hbad hshort
  refine ⟨a, ha, heq, ?_⟩
  dsimp only
  let N := L.card + ∑ i, q i
  let M := N ⌈/⌉ k
  let p := thresholdPrice k q a
  let C := armPrice k q (lengthSum L)
  let f := parityResidual C p
  let A := oddPriceSet p
  change (∑ i, p i) + 2 = M at heq
  change objective (fun i j => (C i j : ℝ)) (used U) < (M : ℝ) at hbad
  have hM : 2 ≤ M := by
    omega
  have hN : 0 < N := by
    by_contra h
    have hNz : N = 0 := by omega
    have hMz : M = 0 := by
      change N ⌈/⌉ k = 0
      rw [hNz]
      simp
    omega
  have hgap : k * M - N < k := ceil_gap_lt hk hN
  have hNle : N ≤ k * M := by
    dsimp only [M]
    exact (ceilDiv_le_iff_le_mul hk).mp le_rfl
  have hgapEq : N + (k * M - N) = k * M := Nat.add_sub_of_le hNle
  have hmul : k * (M - 1) + k = k * M := by
    calc
      _ = k * ((M - 1) + 1) := by ring
      _ = _ := by rw [Nat.sub_add_cancel (by omega)]
  have hstrictN : k * (M - 1) < N := by omega
  have heq' : (∑ i, p i) + 2 = M := by exact heq
  have hcost : objective (fun i j => (C i j : ℝ)) (used U) <
      (∑ i, (p i : ℝ)) + 2 := by
    have heqR : (∑ i, (p i : ℝ)) + 2 = (M : ℝ) := by exact_mod_cast heq'
    rw [heqR]
    exact hbad
  have hs : ∀ i j, C i j = C j i := arm_symmetric k L q
  have hfloor (x : V → V → ℝ) (hx : SubtourFeasible x) :
      (N : ℝ) ≤ k * objective (fun i j => (C i j : ℝ)) x := by
    exact arm_floor hx hk L q hL he
  by_cases hmix : ∃ i j, p i % 2 ≠ p j % 2
  · have hsingleFalse : ¬(A.card = 1 ∨ Aᶜ.card = 1) := by
      intro hsingle
      obtain ⟨x, hx, _, _, hxval⟩ :=
        HalfCuts.TripleWeights.singleton_parity_residual hu hn C hs p hprice hcost hmix hsingle
      have hflo := hfloor x hx
      have hp : (∑ i, (p i : ℝ)) + 1 = ((M - 1 : ℕ) : ℝ) := by
        have : (∑ i, p i) + 1 = M - 1 := by omega
        exact_mod_cast this
      rw [hxval, hp] at hflo
      exact (not_le_of_gt (show ((k * (M - 1) : ℕ) : ℝ) < N by exact_mod_cast hstrictN)
        (by norm_num [Nat.cast_mul] at hflo ⊢; exact hflo))
    have hproper : A.Nonempty ∧ A ≠ Finset.univ := by
      obtain ⟨i, j, hij⟩ := hmix
      have hi : p i % 2 = 0 ∨ p i % 2 = 1 := by omega
      have hj : p j % 2 = 0 ∨ p j % 2 = 1 := by omega
      rcases hi with hi | hi <;> rcases hj with hj | hj
      · exact (hij (hi.trans hj.symm)).elim
      · refine ⟨⟨j, by simp [A, oddPriceSet, Nat.odd_iff, hj]⟩, ?_⟩
        intro h
        have : i ∈ A := h.symm ▸ Finset.mem_univ i
        simp [A, oddPriceSet, Nat.odd_iff, hi] at this
      · refine ⟨⟨i, by simp [A, oddPriceSet, Nat.odd_iff, hi]⟩, ?_⟩
        intro h
        have : j ∈ A := h.symm ▸ Finset.mem_univ j
        simp [A, oddPriceSet, Nat.odd_iff, hj] at this
      · exact (hij (hi.trans hj.symm)).elim
    have hA : 2 ≤ A.card := by
      have hpos : 0 < A.card := Finset.card_pos.mpr hproper.1
      have hne : A.card ≠ 1 := fun h => hsingleFalse (Or.inl h)
      omega
    have hAc : 2 ≤ Aᶜ.card := by
      have hpos : 0 < Aᶜ.card := Finset.card_pos.mpr
        (nonempty_iff_ne_empty.mpr (by simpa [A] using hproper.2))
      have hne : Aᶜ.card ≠ 1 := fun h => hsingleFalse (Or.inr h)
      omega
    obtain ⟨x, hx, hz, hsupp, _, _, _⟩ :=
      HalfCuts.TripleWeights.mixed_parity_residual hu hn C hs p hprice hcost hmix
    refine Or.inl ⟨hmix, hA, hAc, ⟨x, hx, hz, hsupp⟩, ?_⟩
    intro z hzfeas hzres
    have hval := HalfCuts.SubtourFeasible.parity_residual_value hzfeas C p hprice
    have hflo := hfloor z hzfeas
    rw [hzres, add_zero] at hval
    by_contra hcut
    have hcut' : cutWeight z A ≤ 2 := by exact le_of_not_gt hcut
    have hpR : (∑ i, (p i : ℝ)) = ((M - 2 : ℕ) : ℝ) := by
      have : (∑ i, p i) = M - 2 := by omega
      exact_mod_cast this
    dsimp only [A] at hcut' hval
    rw [hpR] at hval
    have hMrel : ((M - 2 : ℕ) : ℝ) + 1 = (M - 1 : ℕ) := by
      exact_mod_cast (show M - 2 + 1 = M - 1 by omega)
    have hupper : objective (fun i j => (C i j : ℝ)) z ≤ (M - 1 : ℕ) := by
      linarith
    have hstrictR : ((k * (M - 1) : ℕ) : ℝ) < N := by exact_mod_cast hstrictN
    norm_num [Nat.cast_mul] at hflo hupper hstrictR
    nlinarith
  · push_neg at hmix
    have hAshape : A = ∅ ∨ A = univ := by
      have hcard : 0 < Fintype.card V := by omega
      obtain ⟨i⟩ := Fintype.card_pos_iff.mp hcard
      have hi : p i % 2 = 0 ∨ p i % 2 = 1 := by omega
      rcases hi with hi | hi
      · left
        ext j
        have hj := hmix j i
        simp [A, oddPriceSet, Nat.odd_iff, hj, hi]
      · right
        ext j
        have hj := hmix j i
        simp [A, oddPriceSet, Nat.odd_iff, hj, hi]
    have hcutZero (x : V → V → ℝ) : cutWeight x A = 0 := by
      rcases hAshape with hA | hA <;> rw [hA] <;> simp [cutWeight, crossWeight]
    have hvalueY := HalfCuts.SubtourFeasible.parity_residual_value hu.feasible C p hprice
    have hfY : objective (fun i j => (f i j : ℝ)) (used U) < 2 := by
      rw [hcutZero] at hvalueY
      dsimp only [f]
      linarith
    refine Or.inr ⟨hmix, hfY, ?_⟩
    intro x hx
    have hvalue := HalfCuts.SubtourFeasible.parity_residual_value hx C p hprice
    have hflo := hfloor x hx
    rw [hcutZero] at hvalue
    have hpR : (∑ i, (p i : ℝ)) = ((M - 2 : ℕ) : ℝ) := by
      have : (∑ i, p i) = M - 2 := by omega
      exact_mod_cast this
    rw [hpR] at hvalue
    have hstrictR : ((k * (M - 1) : ℕ) : ℝ) < N := by exact_mod_cast hstrictN
    have hMrel : ((M - 2 : ℕ) : ℝ) + 1 = (M - 1 : ℕ) := by
      exact_mod_cast (show M - 2 + 1 = M - 1 by omega)
    norm_num [Nat.cast_mul] at hflo hstrictR
    nlinarith

#print axioms threshold_sum_add_two_le
#print axioms exists_threshold_add_two
#print axioms exists_threshold_add_two_or_three
#print axioms TripleWeights.threshold_residual

end
end HalfCuts
