import PartitionTour

/-!
# A perfect matching with signed edge prices

The price of a mark is the difference of two nonnegative costs.
The matching costs at most one third of the total.
-/

namespace RailBridge

open Finset

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

theorem cheap_triangle_matching
    (R : Equiv.Perm (I × Bool)) (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : I × Bool ↦ g p.1 ≠ g (R p).1).card)
    (htri : ∀ p, R (R (R p)) = p)
    (a b : I × Bool → ℝ) (ha : ∀ p, 0 ≤ a p) (hb : ∀ p, 0 ≤ b p) :
    ∃ D : Finset I,
      (∀ p : I × Bool,
        (if p.1 ∈ D then 1 else 0) +
          (if (R p).1 ∈ D then 1 else 0) +
          (if (R (R p)).1 ∈ D then 1 else 0) = (1 : ℕ)) ∧
      3 * (∑ p : I × Bool, if p.1 ∈ D then a p - b p else 0) ≤
        ∑ p, (a p - b p) := by
  let T := trianglePorts R
  let tag := fun p : I × Bool ↦ (R.symm p).1
  let A := fun i : I ↦ a (i, false) + a (i, true)
  let w := fun p : I × Bool ↦ b (R.symm p)
  have hT : T = univ := by
    ext p
    simp [T, trianglePorts, htri]
  obtain ⟨price, hprice, hcharge⟩ := penalty_price T tag A w
    (fun i ↦ add_nonneg (ha (i, false)) (ha (i, true))) (fun p ↦ hb (R.symm p))
  obtain ⟨D, hd, S, hs⟩ := cheap_factors R hR h4 price hprice
  let U := T.filter fun p ↦ tag p ∈ D
  obtain ⟨hlo, hpoint⟩ := triangle_count R D S (hs S (by simp)).2
  have hlo' : T.card ≤ 3 * U.card := by simpa [U, tag] using hlo
  obtain ⟨hhi, hvalue⟩ := hcharge D hd hlo'
  have hchoice : ∀ p : I × Bool,
      (if p.1 ∈ D then 1 else 0) +
        (if (R p).1 ∈ D then 1 else 0) +
        (if (R (R p)).1 ∈ D then 1 else 0) = (1 : ℕ) := by
    intro p
    have hp := hpoint hhi p (by simp [trianglePorts, htri])
    have hsymm : R.symm p = R (R p) := by
      apply R.injective
      simpa using (htri p).symm
    simpa [hsymm] using hp
  refine ⟨D, hchoice, ?_⟩
  have hAall : (∑ i, A i) = ∑ p : I × Bool, a p := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fintype.sum_bool]
    simp [A, add_comm]
  have hAD : (∑ i ∈ D, A i) =
      ∑ p : I × Bool, if p.1 ∈ D then a p else 0 := by
    rw [Fintype.sum_prod_type]
    calc
      (∑ i ∈ D, A i) = ∑ i, if i ∈ D then A i else 0 := by
        rw [← Finset.sum_filter]
        simp
      _ = ∑ i, ∑ q : Bool, if i ∈ D then a (i, q) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Fintype.sum_bool]
        by_cases hi : i ∈ D <;> simp [A, hi, add_comm]
  have hwall : (∑ p ∈ T, w p) = ∑ p, b p := by
    rw [hT]
    simp only [Finset.sum_filter, mem_univ, if_true, w]
    rw [← Equiv.sum_comp R (fun p ↦ b (R.symm p))]
    simp
  have hwD : (∑ p ∈ U, w p) =
      ∑ p : I × Bool, if p.1 ∈ D then b p else 0 := by
    dsimp [U]
    rw [Finset.sum_filter, hT]
    simp only [Finset.sum_filter, mem_univ, if_true, tag, w]
    rw [← Equiv.sum_comp R (fun p ↦
      if (R.symm p).1 ∈ D then b (R.symm p) else 0)]
    simp
  have hleft : (∑ p : I × Bool, if p.1 ∈ D then a p - b p else 0) =
      (∑ p, if p.1 ∈ D then a p else 0) -
        ∑ p, if p.1 ∈ D then b p else 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p.1 ∈ D <;> simp [hp]
  have hright : (∑ p : I × Bool, (a p - b p)) =
      (∑ p : I × Bool, a p) - (∑ p : I × Bool, b p) := Finset.sum_sub_distrib
  rw [hAD, hwD, hAall, hwall] at hvalue
  rw [hleft, hright]
  linarith

#print axioms RailBridge.cheap_triangle_matching

end

end RailBridge
