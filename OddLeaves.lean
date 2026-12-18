import ParityOrientation
import TipMajority

/-!
# Odd leaf budget

A rooted laminar family admits the parity orientation. The orientation
converts the local majority deviations into the total cut spare.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- Each nonempty laminar multiset permits the removal of a smallest shore first. -/
theorem peel_laminar (L : Multiset (Finset V))
    (hlam : ∀ S ∈ L, ∀ T ∈ L, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S) :
    PeelLaminar L := by
  by_cases hzero : L = 0
  · simpa [hzero] using PeelLaminar.empty (V := V)
  · have hne : L.toFinset.Nonempty := Multiset.toFinset_nonempty.mpr hzero
    obtain ⟨A, hAF, hmin⟩ := Finset.exists_min_image L.toFinset Finset.card hne
    have hAL : A ∈ L := by simpa using hAF
    let R := L.erase A
    have hRL : ∀ S ∈ R, S ∈ L := fun S hS => Multiset.mem_of_mem_erase hS
    have hlamR : ∀ S ∈ R, ∀ T ∈ R, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S := by
      intro S hS T hT
      exact hlam S (hRL S hS) T (hRL T hT)
    have hsmall : R.card < L.card := Multiset.card_erase_lt_of_mem hAL
    have htail : PeelLaminar R := peel_laminar R hlamR
    have hhead : ∀ S ∈ R, A ⊆ S ∨ Disjoint A S := by
      intro S hS
      rcases hlam A hAL S (hRL S hS) with hdisj | hAS | hSA
      · exact Or.inr hdisj
      · exact Or.inl hAS
      · have hAc : A.card ≤ S.card := hmin S (by simpa using hRL S hS)
        have hEq : S = A := Finset.eq_of_subset_of_card_le hSA hAc
        exact Or.inl (by simp [hEq])
    rw [← Multiset.cons_erase hAL]
    exact PeelLaminar.cons hhead htail
termination_by L.card
decreasing_by exact hsmall

private theorem tipSlack_sum_identity {U : V → V → V → ℝ}
    (K : Multiset (Finset V)) :
    (K.map (tipSlack U)).sum = totalSpare U K -
      (K.map fun S =>
        weigh U (fun a b d => (majorityBit S a b d : ℝ)) - (S.card : ℝ)).sum := by
  unfold totalSpare
  induction K using Multiset.induction_on with
  | empty => simp
  | cons S K ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have heq : (fun a b d => (majorityBit S a b d : ℝ)) = major S := by
      funext a b d
      exact majorityBit_cast S a b d
    rw [ih, heq]
    change (spare U S + (S.card : ℝ) - weigh U (major S)) + _ = _
    ring

/-- The oriented majority account equals the odd charge plus all cut spare. -/
theorem oriented_accounting {U : V → V → V → ℝ} (hu : TripleWeights U)
    (r : V) (q : V → ℕ) (L K : Multiset (Finset V)) (c : ℝ)
    (ho : OrientedParity r q L K c) :
    leafOddMass q + (K.map (tipSlack U)).sum =
      weigh U (oddCharge r q L) + totalSpare U K := by
  have hid := oriented_parity_identity hu r q L K c ho
  have hsum := tipSlack_sum_identity (U := U) K
  linarith

/-- For even denominators, the error and cut spare give a bound on the number of odd leaves. -/
theorem odd_budget {U : V → V → V → ℝ} (hu : TripleWeights U)
    {k : ℕ} (hk : 0 < k) (hke : Even k) (r : V) (q : V → ℕ)
    (L : Multiset (Finset V))
    (hlam : ∀ S ∈ L, ∀ T ∈ L, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S)
    (hr : ∀ S ∈ L, r ∉ S)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hlarge : ∀ S ∈ L, large S) :
    leafOddMass q ≤ weigh U (triError k q (lengthSum L)) + totalSpare U L := by
  have hp := peel_laminar L hlam
  obtain ⟨K, c, hcard, hK, hlen, ho⟩ :=
    exists_oriented_parity r q L hp hr he hlarge
  exact oriented_odd_budget hu hk hke r q L K c hr he ho hK hcard hlen

#print axioms peel_laminar
#print axioms oriented_accounting
#print axioms odd_budget
end
end HalfCuts
