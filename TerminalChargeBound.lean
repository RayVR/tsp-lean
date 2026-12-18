import TipAssignment
import TriangleCharge

/-!
# A joint bound for three terminal cuts
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

/-- The cost of three terminal shores and each leaf with a nonzero remainder. -/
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
  let X := univ.filter fun i => ¬ k ∣ q i
  let D := lengthSum L
  let H := fun a b c => (hits X a b c : ℝ)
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
    refine le_trans (tip_assignment q hab hac hbc hA hB hC i j l
      (legLen L i j l) (legLen L j i l) (legLen L l i j) ?_) (triangle_charge hk q L he i j l)
    exact fun S hS => ⟨hl S hS i j l, hl S hS j i l, hl S hS l i j⟩
  have hP : weigh U P = 3 * objective (fun i j => (D i j : ℝ)) (used U) :=
    weigh_perimeter hu (fun i j => (D i j : ℝ))
  have hH : weigh U H = 3 * (X.card : ℝ) := weigh_hits hu X
  simp only [map_add, map_smul, smul_eq_mul, hH, hP] at hpay
  have hs := (terminal_sends hu ha hb hc hr hm hD).2
  have hnn : 0 ≤ totalSpare U L := by
    have := (terminal_sends hu ha hb hc hr hm hD).1
    linarith [spare_nonneg hu ha, spare_nonneg hu hb, spare_nonneg hu hc]
  dsimp only [X, D] at hpay
  linarith only [hpay, totalSpare_price hu L, hnn, mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) k)]

#print axioms three_terminal_charge
end
end HalfCuts
