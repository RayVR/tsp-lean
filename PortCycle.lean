import JoinLift
import MatchingLift

/-!
# A connected graph for a specified set of odd ports

Divide the odd ports into two sets of the same size.
Use the more expensive half as leaves.
Connect each leaf to a different port of the other half.
A cycle connects the ports that remain.
-/

namespace RailBridge.Join

open Finset

noncomputable section

variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]

omit [Fintype P] [Nonempty P] in
private theorem split_odd_ports (M : Finset P) (hM : Even M.card) (z : P → ℝ) :
    ∃ A B : Finset P, Disjoint A B ∧ A ∪ B = M ∧ A.card = B.card ∧
      (∑ x ∈ A, z x) ≤ ∑ x ∈ B, z x := by
  obtain ⟨m, hm⟩ := hM
  obtain ⟨A, hA, ha⟩ := exists_subset_card_eq (show m ≤ M.card by omega)
  let B := M \ A
  have hd : Disjoint A B := disjoint_sdiff_self_right
  have hu : A ∪ B = M := union_sdiff_of_subset hA
  have hc : A.card = B.card := by
    have := card_union_of_disjoint hd
    rw [hu] at this
    omega
  rcases le_total (∑ x ∈ A, z x) (∑ x ∈ B, z x) with h|h
  · exact ⟨A, B, hd, hu, hc, h⟩
  · exact ⟨B, A, hd.symm, (union_comm _ _).trans hu, hc.symm, h⟩

theorem port_cycle (M : Finset P) (hM : Even M.card) (z : P → ℝ) :
    ∃ (D : Type) (_ : Fintype D) (d : D → P × P),
      Fintype.card D = Fintype.card P ∧ Connected d univ ∧
      (∀ f : P → ZMod 2, (∑ i, (f (d i).1 + f (d i).2)) = ∑ x ∈ M, f x) ∧
      (∑ i, (z (d i).1 + z (d i).2)) ≤ 2 * ∑ p, z p := by
  obtain ⟨A, B, hd, hu, hc, hcost⟩ := split_odd_ports M hM z
  have hB : B.card < Fintype.card P := by
    have hm := card_le_univ M
    rw [← hu, card_union_of_disjoint hd] at hm
    have := Fintype.card_pos (α := P)
    omega
  let X := ↥(Bᶜ : Finset P)
  haveI : Nonempty X := by
    apply Fintype.card_pos_iff.mp
    rw [Fintype.card_coe, card_compl]
    omega
  let π : ↥B ≃ ↥A := Fintype.equivOfCardEq (by simp [hc])
  obtain ⟨σ, hσ⟩ := MatchingLift.connected_order (I := X)
  let D := ↥B ⊕ X
  let d : D → P × P := Sum.elim (fun u : ↥B => (u.val, (π u).val))
    (fun x : X => (x.val, (σ x).val))
  have ident {R : Type} [AddCommMonoid R] (f : P → R) :
      (∑ i, (f (d i).1 + f (d i).2)) = ((∑ x ∈ B, f x) + ∑ x ∈ A, f x) +
        ((∑ x ∈ Bᶜ, f x) + ∑ x ∈ Bᶜ, f x) := by
    simp only [D, d, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_add_distrib]
    rw [Equiv.sum_comp π (fun x => f x.val), Equiv.sum_comp σ (fun x => f x.val)]
    rw [sum_coe_sort B f, sum_coe_sort A f, sum_coe_sort Bᶜ f]
    rw [add_add_add_comm]
  refine ⟨D, inferInstance, d, ?_, ?_, ?_, ?_⟩
  · simp only [D, X, Fintype.card_sum, Fintype.card_coe, card_compl]
    omega
  · intro f hf
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have hcycle (x : X) : f x.val = f x₀.val :=
      hσ (fun y => f y.val) (fun y => (hf (.inr y) (mem_univ _)).symm) x x₀
    have hall (x : P) : f x = f x₀.val := by
      by_cases hx : x ∈ B
      · let y := π ⟨x, hx⟩
        have hy : y.val ∈ Bᶜ := mem_compl.mpr (disjoint_left.mp hd y.property)
        exact (hf (.inl ⟨x,hx⟩) (mem_univ _)).trans (hcycle ⟨y.val,hy⟩)
      · exact hcycle ⟨x, mem_compl.mpr hx⟩
    exact fun x y => (hall x).trans (hall y).symm
  · intro f
    rw [ident, zmod_two_double, add_zero, ← hu, sum_union hd, add_comm]
  · rw [ident, ← sum_add_sum_compl B z]
    linarith

#print axioms port_cycle

end
end RailBridge.Join
