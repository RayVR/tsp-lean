import TipAssignment
import TriangleCharge

/-!
# A joint bound for three terminal cuts
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

/-- Three terminal shores and all leaf residues have a joint charge bound. -/
theorem three_terminal_residue (hu : TripleWeights U)
    {k : ℕ} (hk : 2 ≤ k) (q : V → ℕ) (L : Multiset (Finset V))
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    {A B C : Finset V} {R : Multiset (Finset V)}
    (ha : large A) (hb : large B) (hc : large C)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (hr : ∀ S ∈ R, large S) (hm : L.card = R.card + 3)
    (hD : ∀ i j, lengthSum L i j =
      across A i j + across B i j + across C i j + lengthSum R i j)
    (hA : ∀ i ∈ A, k ∣ q i) (hB : ∀ i ∈ B, k ∣ q i) (hC : ∀ i ∈ C, k ∣ q i) :
    3 * (∑ i, (residueCharge k (q i) : ℝ)) + 6 * k ≤
      4 * (L.card : ℝ) + ((k : ℝ) + 1) *
        (weigh U (triError k q (lengthSum L)) + totalSpare U L) := by
  let D := lengthSum L
  let r := fun i => residueCharge k (q i)
  let H := fun a b c => ((r a + r b + r c : ℕ) : ℝ)
  let P := fun a b c => (D a b : ℝ) + D a c + D b c
  have hl (S : Finset V) (hS : S ∈ ({A, B, C} : Finset (Finset V))) :
      ∀ i j l, i ∈ S → j ∉ S → l ∉ S → 0 < legLen L i j l := by
    have h : ∀ i j l, i ∈ S → j ∉ S → l ∉ S →
        lengthSum L j l + 2 ≤ lengthSum L i j + lengthSum L i l := by
      obtain ⟨ha',hb',hc'⟩ := terminal_leg hD
      simp only [mem_insert, mem_singleton] at hS
      rcases hS with rfl | rfl | rfl
      · exact ha'
      · exact hb'
      · exact hc'
    intro i j l hi hj hl'
    have := h i j l hi hj hl'
    unfold legLen
    omega
  have hpay : weigh U (H + (k : ℝ) • (sends A + sends B + sends C)) ≤
      weigh U (((1:ℝ)/2) • P + ((k:ℝ) + 1) • triError k q D) := by
    refine weigh_le hu fun i j l => ?_
    simp only [H, P, D, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_div, inv_mul_eq_div]
    refine le_trans (tip_assignment_residue q hab hac hbc hA hB hC i j l
      (legLen L i j l) (legLen L j i l) (legLen L l i j) ?_) (triangle_charge hk q L he i j l)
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
  have hs := (terminal_sends hu ha hb hc hr hm hD).2
  have hnn : 0 ≤ totalSpare U L := by
    have := (terminal_sends hu ha hb hc hr hm hD).1
    linarith [spare_nonneg hu ha, spare_nonneg hu hb, spare_nonneg hu hc]
  dsimp only [r, D] at hpay
  linarith only [hpay, totalSpare_price hu L, hnn, mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) k)]

/-- Each nonzero residue gives the former unit charge bound. -/
theorem three_terminal_charge (hu : TripleWeights U)
    {k : ℕ} (hk : 2 ≤ k) (q : V → ℕ) (L : Multiset (Finset V))
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    {A B C : Finset V} {R : Multiset (Finset V)}
    (ha : large A) (hb : large B) (hc : large C)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (hr : ∀ S ∈ R, large S) (hm : L.card = R.card + 3)
    (hD : ∀ i j, lengthSum L i j =
      across A i j + across B i j + across C i j + lengthSum R i j)
    (hA : ∀ i ∈ A, k ∣ q i) (hB : ∀ i ∈ B, k ∣ q i) (hC : ∀ i ∈ C, k ∣ q i) :
    3 * ((univ.filter fun i => ¬ k ∣ q i).card : ℝ) + 6 * k ≤
      4 * (L.card : ℝ) + ((k : ℝ) + 1) *
        (weigh U (triError k q (lengthSum L)) + totalSpare U L) := by
  have hres := three_terminal_residue hu hk q L he ha hb hc hab hac hbc hr hm hD hA hB hC
  have hterm (i : V) : (if ¬k ∣ q i then (1 : ℝ) else 0) ≤
      residueCharge k (q i) := by
    by_cases hi : k ∣ q i
    · simp [hi, residueCharge]
    · have hk0 : 0 < k := by omega
      have hrpos : 0 < q i % k := by
        rw [Nat.pos_iff_ne_zero]
        exact fun hz => hi (Nat.dvd_iff_mod_eq_zero.mpr hz)
      have hrlt := Nat.mod_lt (q i) hk0
      simp [hi, residueCharge]
      omega
  have hsum := sum_le_sum fun i (_ : i ∈ (univ : Finset V)) => hterm i
  change (∑ i, if ¬k ∣ q i then (1 : ℝ) else 0) ≤
    ∑ i, (residueCharge k (q i) : ℝ) at hsum
  rw [Finset.sum_boole] at hsum
  linarith

#print axioms three_terminal_residue
#print axioms three_terminal_charge
end
end HalfCuts
