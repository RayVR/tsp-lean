import MixedTerminals
import TerminalChargeBound
import FiveResidues
import StrictGap

/-!
# The denominator-six residue obstruction

The parity budget forces thirteen splits and even leaf prices.
The terminal charge bound is too small for these residues.
-/

namespace HalfCuts

open Finset FractionalCuts CutObjectives

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {U : V → V → V → ℝ}

/-- A denominator-six violation cannot have the remaining large residue pattern. -/
theorem six_residue_exclusion (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V)
    (r : V) (L : Multiset (Finset V)) (q : V → ℕ)
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (hl : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hcard : 13 ≤ L.card)
    (hgap : 6 * ((L.card + ∑ i, q i) ⌈/⌉ 6) -
      (L.card + ∑ i, q i) = 5)
    (hresidue : 30 < L.card + ∑ i, q i % 6)
    (hparity : L.card + ∑ i, q i % 2 < 15)
    (hd : ∀ i j, lengthSum L i j < L.card)
    (hbad : objective (fun i j => (armPrice 6 q (lengthSum L) i j : ℝ)) (used U) <
      (((L.card + ∑ i, q i) ⌈/⌉ 6 : ℕ) : ℝ)) : False := by
  have hstrict := strict_gap hu hn (by decide : 0 < 6) r L q hm hl he hbad
  dsimp only at hstrict
  rw [hgap] at hstrict
  norm_num at hstrict
  have hm_lt : L.card < 15 := by omega
  let N := L.card + ∑ i, q i
  let M := N ⌈/⌉ 6
  let O := ∑ i, q i % 2
  change L.card + O < 15 at hparity
  have hNle : N ≤ 6 * M := (ceilDiv_le_iff_le_mul (by decide : 0 < 6)).mp le_rfl
  have hNM : N + 5 = 6 * M := by
    dsimp only [N, M] at hNle ⊢
    omega
  have hNMmod : (N + 5) % 2 = 0 := by rw [hNM]; omega
  have hsumMod := Finset.sum_nat_mod univ 2 q
  have hm13 : L.card = 13 := by
    dsimp only [N, O] at hNMmod hsumMod
    omega
  have hOzero : O = 0 := by
    dsimp only [N, O] at hNMmod hsumMod
    omega
  have hqeven (i : V) : Even (q i) := by
    rw [Nat.even_iff]
    have hi : q i % 2 ≤ O := by
      dsimp only [O]
      exact Finset.single_le_sum (fun j _ => Nat.zero_le (q j % 2)) (Finset.mem_univ i)
    omega
  have hbudget := triangle_budget hu (by decide : 0 < 6) q L he hbad
  rw [hgap] at hbudget
  norm_num [hm13] at hbudget
  have hsmall : weigh U (triError 6 q (lengthSum L)) + totalSpare U L < 2 := by
    linarith
  obtain ⟨A, B, C, P, ha, hb, hc, hab, hac, hbc, hp, ht, _, hs, hD⟩ :=
    terminal_splits r L hm hl hd (by omega)
  have hD' (i j : V) : lengthSum L i j =
      across B i j + across C i j + across A i j + lengthSum P i j := by
    rw [hD]
    omega
  have hD'' (i j : V) : lengthSum L i j =
      across C i j + across A i j + across B i j + lengthSum P i j := by
    rw [hD]
    omega
  have hA := end_region hab hac (fun S h => (ht S h).1) hD
  have hB := end_region hbc hab.symm (fun S h => (ht S h).2.1) hD'
  have hC := end_region hac.symm hbc.symm (fun S h => (ht S h).2.2) hD''
  have hdefect := mixed_terminal_defect hu (by decide : 2 ≤ 6) q L he
    ha hb hc hab hac hbc hp hs hD hA hB hC
  have hneutral : nonneutralTipCount 6 q A B C = 0 := by
    have hlt : (nonneutralTipCount 6 q A B C : ℝ) < 1 := by linarith
    have hlt' : nonneutralTipCount 6 q A B C < 1 := by exact_mod_cast hlt
    omega
  have hterminal := three_mixed_terminal_residue hu (by decide : 2 ≤ 6) q L he
    ha hb hc hab hac hbc hp hs hD
  rw [hneutral] at hterminal
  norm_num at hterminal
  let R := ∑ i, q i % 6
  let ρ := ∑ i, residueCharge 6 (q i)
  let X := (univ.filter fun i => ¬6 ∣ q i).card
  have hR : 18 ≤ R := by
    dsimp only [R] at ⊢
    omega
  have hpartition : ρ + R = 6 * X := residue_partition (by decide : 0 < 6) q
  have hpoint_le (i : V) : q i % 6 ≤ 2 * residueCharge 6 (q i) := by
    have hmod : q i % 6 % 2 = q i % 2 :=
      Nat.mod_mod_of_dvd (q i) (by decide : 2 ∣ 6)
    have htwo : q i % 2 = 0 := Nat.even_iff.mp (hqeven i)
    have hlt := Nat.mod_lt (q i) (by decide : 0 < 6)
    by_cases hi : 6 ∣ q i
    · have hz := Nat.dvd_iff_mod_eq_zero.mp hi
      simp [residueCharge, hi, hz]
    · rw [residueCharge, if_neg hi]
      omega
  have htwice : R ≤ 2 * ρ := by
    dsimp only [R, ρ]
    calc
      ∑ i, q i % 6 ≤ ∑ i, 2 * residueCharge 6 (q i) :=
        Finset.sum_le_sum fun i _ => hpoint_le i
      _ = 2 * ∑ i, residueCharge 6 (q i) := by rw [Finset.mul_sum]
  have hRmod : R % 6 = 0 := by
    have hs := Finset.sum_nat_mod univ 6 q
    dsimp only [N, R] at hNM hs
    rw [hm13] at hNM
    omega
  have hrho : 12 ≤ ρ := by omega
  have hrho_real : (12 : ℝ) ≤ ∑ i, (residueCharge 6 (q i) : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast hrho
  rw [hm13] at hterminal
  norm_num at hterminal
  linarith

#print axioms six_residue_exclusion

end

end HalfCuts
