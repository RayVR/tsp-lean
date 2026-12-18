import FiveResidues
import ThresholdGap

/-!
# Endpoint threshold deficits

The first and last threshold levels control the two residue orientations.
-/

namespace HalfCuts

open Finset FractionalCuts CutObjectives

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {U : V → V → V → ℝ}

omit [Fintype V] [DecidableEq V] in
/-- The endpoint threshold prices split each leaf into its quotient and one residue unit. -/
theorem thresholdPrice_endpoints (q : V → ℕ) (i : V) :
    5 * (thresholdPrice 5 q 0 i + thresholdPrice 5 q 4 i) =
      2 * q i - q i % 5 + residueCharge 5 (q i) := by
  change 5 *
      ((2 * (q i / 10) +
          ((if 0 < q i % 10 then 1 else 0) +
            if 10 ≤ q i % 10 + 0 then 1 else 0)) +
        (2 * (q i / 10) +
          ((if 4 < q i % 10 then 1 else 0) +
            if 10 ≤ q i % 10 + 4 then 1 else 0))) = _
  have hr := Nat.mod_lt (q i) (by decide : 0 < 10)
  have hq := Nat.mod_add_div (q i) 10
  have hq5 := Nat.mod_add_div (q i) 5
  by_cases hd : 5 ∣ q i
  · have hz := Nat.dvd_iff_mod_eq_zero.mp hd
    interval_cases h10 : q i % 10 <;> simp [residueCharge, hd, hz, h10] <;> omega
  · have hp : 0 < q i % 5 := Nat.pos_of_ne_zero
        (fun hz => hd (Nat.dvd_iff_mod_eq_zero.mpr hz))
    interval_cases h10 : q i % 10 <;> simp [residueCharge, hd, h10] <;> omega

/-- Each threshold level stays two units below the rounded target. -/
theorem threshold_sum_add_two_le (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V)
    (q : V → ℕ) (L : Multiset (Finset V))
    (hL : ∀ S ∈ L, S.Nonempty ∧ S ≠ univ)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hbad : objective (fun i j => (armPrice 5 q (lengthSum L) i j : ℝ)) (used U) <
      (((L.card + ∑ i, q i) ⌈/⌉ 5 : ℕ) : ℝ))
    (hgap : 5 * ((L.card + ∑ i, q i) ⌈/⌉ 5) -
      (L.card + ∑ i, q i) = 4)
    (a : ℕ) (ha : a < 5) :
    (∑ i, thresholdPrice 5 q a i) + 2 ≤ (L.card + ∑ i, q i) ⌈/⌉ 5 := by
  let M := (L.card + ∑ i, q i) ⌈/⌉ 5
  let C := armPrice 5 q (lengthSum L)
  let p := thresholdPrice 5 q a
  have hbase := SubtourFeasible.thresholdPrice_le hu.feasible (by decide : 0 < 5)
    q (lengthSum L) he ha
  have hltR : ((∑ i, p i : ℕ) : ℝ) < M := by
    rw [Nat.cast_sum]
    exact hbase.trans_lt hbad
  have hlt : (∑ i, p i) < M := by exact_mod_cast hltR
  by_contra! hfail
  change M < (∑ i, p i) + 2 at hfail
  have heq : (∑ i, p i) + 1 = M := by omega
  by_cases hmix : ∃ i j, p i % 2 ≠ p j % 2
  · have hstrong := SubtourFeasible.thresholdPrice_parity_le hu.feasible
      (by decide : 0 < 5) q (lengthSum L) he ha hmix
    have := hstrong.trans_lt hbad
    change (∑ i, (p i : ℝ)) + 1 < (M : ℝ) at this
    have heqR : (∑ i, (p i : ℝ)) + 1 = (M : ℝ) := by exact_mod_cast heq
    linarith
  · push_neg at hmix
    have hcost : objective (fun i j => (C i j : ℝ)) (used U) <
        (∑ i, (p i : ℝ)) + 1 := by
      change _ < (∑ i, (thresholdPrice 5 q a i : ℝ)) + 1
      have heqR : (∑ i, (thresholdPrice 5 q a i : ℝ)) + 1 = (M : ℝ) := by
        exact_mod_cast heq
      rw [heqR]
      exact hbad
    obtain ⟨x, hx, hxval⟩ := unit_residual hu hn C
      (arm_symmetric 5 L q) p hmix
      (thresholdPrice_pair (by decide : 0 < 5) q (lengthSum L) he ha) hcost
    have hfloor := arm_floor hx (by decide : 0 < 5) L q hL he
    change ((L.card + ∑ i, q i : ℕ) : ℝ) ≤ 5 *
      objective (fun i j => (C i j : ℝ)) x at hfloor
    rw [hxval] at hfloor
    have hfloorN : L.card + ∑ i, q i ≤ 5 * ∑ i, p i := by
      exact_mod_cast hfloor
    dsimp only [M] at heq
    omega

/-- The two endpoint thresholds give the denominator-five residue inequality. -/
theorem endpoint_threshold_bound (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V)
    (q : V → ℕ) (L : Multiset (Finset V))
    (hL : ∀ S ∈ L, S.Nonempty ∧ S ≠ univ)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hbad : objective (fun i j => (armPrice 5 q (lengthSum L) i j : ℝ)) (used U) <
      (((L.card + ∑ i, q i) ⌈/⌉ 5 : ℕ) : ℝ))
    (hgap : 5 * ((L.card + ∑ i, q i) ⌈/⌉ 5) -
      (L.card + ∑ i, q i) = 4) :
    fiveResidueMass q + 18 ≤ fiveResidueCharge q + 3 * L.card := by
  let M := (L.card + ∑ i, q i) ⌈/⌉ 5
  let p := fun a i => thresholdPrice 5 q a i
  let s := fun a => ∑ i, p a i
  let deficit := fun a => M - 1 - s a
  have hlevel (a : ℕ) (ha : a < 5) : s a + 2 ≤ M := by
    exact threshold_sum_add_two_le hu hn q L hL he hbad hgap a ha
  have hdefeq (a : ℕ) (ha : a < 5) : deficit a + s a + 1 = M := by
    dsimp only [deficit]
    have := hlevel a ha
    omega
  have hdefpos (a : ℕ) (ha : a < 5) : 1 ≤ deficit a := by
    dsimp only [deficit]
    have := hlevel a ha
    omega
  have hsumLevels : ∑ a ∈ range 5, s a = ∑ i, q i := by
    exact thresholdPrice_sum (by decide : 0 < 5) q
  have hsumDeficit : (∑ a ∈ range 5, deficit a) + (∑ i, q i) + 5 = 5 * M := by
    rw [← hsumLevels]
    calc
      (∑ a ∈ range 5, deficit a) + (∑ a ∈ range 5, s a) + 5 =
          ∑ a ∈ range 5, (deficit a + s a + 1) := by
            simp only [sum_add_distrib]
            simp
      _ = ∑ _a ∈ range 5, M := sum_congr rfl fun a ha => hdefeq a (mem_range.mp ha)
      _ = 5 * M := by simp
  have hNle : L.card + ∑ i, q i ≤ 5 * M := by
    dsimp only [M]
    exact (ceilDiv_le_iff_le_mul (by decide : 0 < 5)).mp le_rfl
  have hNeq : L.card + (∑ i, q i) + 4 = 5 * M := by
    dsimp only [M] at hNle ⊢
    omega
  have hsumDeficit' : (∑ a ∈ range 5, deficit a) + 1 = L.card := by omega
  have htotal :
      deficit 0 + deficit 1 + deficit 2 + deficit 3 + deficit 4 + 1 = L.card := by
    norm_num [sum_range_succ] at hsumDeficit' ⊢
    exact hsumDeficit'
  have hend : deficit 0 + deficit 4 + 4 ≤ L.card := by
    have h1 := hdefpos 1 (by decide)
    have h2 := hdefpos 2 (by decide)
    have h3 := hdefpos 3 (by decide)
    omega
  have hpoint (i : V) :
      5 * (p 0 i + p 4 i) + q i % 5 = 2 * q i + residueCharge 5 (q i) := by
    dsimp only [p]
    have h := thresholdPrice_endpoints q i
    have hr := Nat.mod_lt (q i) (by decide : 0 < 5)
    omega
  have hpends : 5 * (s 0 + s 4) + fiveResidueMass q =
      2 * (∑ i, q i) + fiveResidueCharge q := by
    dsimp only [s, p]
    rw [fiveResidueMass, fiveResidueCharge]
    calc
      5 * ((∑ i, thresholdPrice 5 q 0 i) + ∑ i, thresholdPrice 5 q 4 i) +
          ∑ i, q i % 5 =
          ∑ i, (5 * (thresholdPrice 5 q 0 i + thresholdPrice 5 q 4 i) +
            q i % 5) := by
              rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      _ = ∑ i, (2 * q i + residueCharge 5 (q i)) :=
        sum_congr rfl fun i _ => hpoint i
      _ = 2 * (∑ i, q i) + ∑ i, residueCharge 5 (q i) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hendsum :
      5 * (deficit 0 + deficit 4) + fiveResidueCharge q =
        2 * (L.card - 1) + fiveResidueMass q := by
    have h0 := hdefeq 0 (by decide)
    have h4 := hdefeq 4 (by decide)
    have hmpos : 1 ≤ L.card := by
      have := hdefpos 0 (by decide)
      omega
    omega
  omega

#print axioms thresholdPrice_endpoints
#print axioms threshold_sum_add_two_le
#print axioms endpoint_threshold_bound

end

end HalfCuts
