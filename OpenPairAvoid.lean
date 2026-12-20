import OpenPairCore

/-!
# Restrict repairs to the specified edges

The proof adds a large price to each edge in `Bᶜ`.
Then each repair set that obeys the price bound is a subset of `B`.
Because no edge in `B` has the root as an endpoint, no edge in the repair set has the root as an endpoint.
-/

namespace RailBridge.TwoPort
open Finset

private lemma neg_sum_abs_le_sum {I : Type} [Fintype I] (u : I → ℝ) (D : Finset I) :
    -(∑ i, |u i|) ≤ ∑ i ∈ D, u i := by
  have h1 : ∑ i ∈ D, -|u i| ≤ ∑ i ∈ D, u i :=
    sum_le_sum fun i _ => neg_abs_le (u i)
  have h2 : ∑ i ∈ D, |u i| ≤ ∑ i, |u i| :=
    sum_le_sum_of_subset_of_nonneg (subset_univ D) fun i _ _ => abs_nonneg (u i)
  rw [sum_neg_distrib] at h1
  linarith

variable {I : Type} [Fintype I] [DecidableEq I] {R : Equiv.Perm (I × Bool)} {r : I}
  {D : Finset I} {S H : Finset (I × Bool)}

theorem avoid_root (B : Finset (I × Bool))
    (hB : ∀ p ∈ B, p.1 ≠ r ∧ (R p).1 ≠ r)
    (hp : ∀ w : I × Bool → ℝ, (∀ p, 0 ≤ w p) → ∀ u : I → ℝ,
      ∃ (D : Finset I) (S H : Finset (I × Bool)),
        (∀ p, (portDegree R S p : ZMod 2) = if p.1 ∈ D then 0 else 1) ∧
        Connected (fun p => (p.1, (R p).1)) (S ∪ H) ∧
        Connected (fun p => (p.1, (R p).1)) (Sᶜ ∪ H) ∧
        (∑ p ∈ H, w p) + (∑ i ∈ D, u i) ≤ (∑ p ∈ B, w p) / 6 + (∑ i, u i) / 3)
    (w : I × Bool → ℝ) (hw : ∀ p, 0 ≤ w p) (u : I → ℝ) :
    ∃ (D : Finset I) (S H : Finset (I × Bool)),
      (∀ p, (portDegree R S p : ZMod 2) = if p.1 ∈ D then 0 else 1) ∧
      Connected (fun p => (p.1, (R p).1)) (S ∪ H) ∧
      Connected (fun p => (p.1, (R p).1)) (Sᶜ ∪ H) ∧
      (∀ p ∈ H, p.1 ≠ r ∧ (R p).1 ≠ r) ∧
      (∑ p ∈ H, w p) + (∑ i ∈ D, u i) ≤ (∑ p ∈ B, w p) / 6 + (∑ i, u i) / 3 := by
  let M : ℝ := (∑ p ∈ B, w p) / 6 + (∑ i, u i) / 3 + (∑ i, |u i|) + 1
  have hB0 : 0 ≤ ∑ p ∈ B, w p := sum_nonneg fun p _ => hw p
  have hu0 : -(∑ i, |u i|) ≤ ∑ i, u i := by
    simpa using neg_sum_abs_le_sum u univ
  have hM : 0 ≤ M := by
    have habs : 0 ≤ ∑ i, |u i| := sum_nonneg fun i _ => abs_nonneg (u i)
    dsimp only [M]
    linarith
  let w' : I × Bool → ℝ := fun p => if p ∈ B then w p else w p + M
  have hw' : ∀ p, 0 ≤ w' p := by
    intro p
    dsimp only [w']
    split_ifs
    · exact hw p
    · linarith [hw p]
  obtain ⟨D, S, H, hdeg, hred, hblue, hcost⟩ := hp w' hw' u
  have hsumB : ∑ p ∈ B, w' p = ∑ p ∈ B, w p :=
    sum_congr rfl fun p hp => if_pos hp
  rw [hsumB] at hcost
  have hH : H ⊆ B := by
    intro p hpH
    by_contra hpB
    have hle : w' p ≤ ∑ q ∈ H, w' q := single_le_sum (fun q _ => hw' q) hpH
    have hwp : w' p = w p + M := if_neg hpB
    have hD : -(∑ i, |u i|) ≤ ∑ i ∈ D, u i := neg_sum_abs_le_sum u D
    dsimp only [M] at hwp
    linarith [hw p]
  refine ⟨D, S, H, hdeg, hred, hblue, fun p hpH => hB p (hH hpH), ?_⟩
  have hsumH : ∑ p ∈ H, w p = ∑ p ∈ H, w' p :=
    sum_congr rfl fun p hpH => (if_pos (hH hpH)).symm
  rw [hsumH]
  exact hcost

#print axioms avoid_root

end RailBridge.TwoPort
