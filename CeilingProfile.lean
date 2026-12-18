import CompleteRadii
import UpperResidues

/-!
# Ceiling prices two units below the rounded target

A strict diameter bound gives three terminal shores.
The strict separator bound and the two largest split counts
then give restrictions on both sides of the gap.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

/-- Two terminal shores would give a pair at full distance. -/
theorem three_terminal_sides {L : Multiset (Finset V)} {r : V}
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (hl : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    (hd : ∀ i j, lengthSum L i j < L.card) :
    3 ≤ (terminalSides L).card := by
  have htwo := terminalSides_two_le hm hl (Nat.zero_lt_of_lt (hd r r))
  by_contra! hlt
  obtain ⟨A,B,_,he⟩ := card_eq_two.mp (show (terminalSides L).card = 2 by omega)
  have ha : terminalSide L A := mem_terminalSides.mp (by simp [he])
  have hb : terminalSide L B := mem_terminalSides.mp (by simp [he])
  obtain ⟨a,ha'⟩ := ha.2.1
  obtain ⟨b,hb'⟩ := hb.2.1
  have hinc (S : Finset V) (hS : S ∈ splitSides L) : a ∈ S ∨ b ∈ S := by
    obtain ⟨T,ht,hs⟩ := exists_terminal_subset hm hl hS
    have hh := mem_terminalSides.mpr ht
    rw [he,mem_insert,mem_singleton] at hh
    rcases hh with rfl|rfl
    · exact .inl (hs ha')
    · exact .inr (hs hb')
  have hall (S : Finset V) (hS : S ∈ L) : across S a b = 1 := by
    have hs : S ∈ splitSides L := mem_union_left _ (Multiset.mem_toFinset.mpr hS)
    have h := hinc S hs
    have hc := hinc Sᶜ (compl_mem_splitSides.mpr hs)
    simp only [mem_compl] at hc
    rcases h with h | h <;> rcases hc with hc | hc <;> first | contradiction | simp [across,h,hc]
  have heq : lengthSum L a b = L.card := by
    unfold lengthSum
    rw [Multiset.map_congr rfl (g := fun _ => 1) hall]
    simp
  exact (hd a b).ne heq

/-- In the case of a two-unit price deficit, the separator gives a lower split bound. -/
theorem ceiling_gap_bound (hu : TripleWeights U) (hn : 3 ≤ Fintype.card V)
    {k : ℕ} (hk : 2 ≤ k) (r : V) (L : Multiset (Finset V)) (q : V → ℕ)
    (hm : ∀ S ∈ L, large S ∧ r ∉ S)
    (hl : ∀ A ∈ L, ∀ B ∈ L, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    (he : ∀ i j, Even (lengthSum L i j + q i + q j))
    (hd : ∀ a b, lengthSum L a b < L.card) (g : ℕ)
    (hgap : L.card + (∑ i, q i) + g = k * ((L.card + ∑ i, q i) ⌈/⌉ k))
    (hrem : 5*k < L.card + ∑ i, q i % k) (hsmall : L.card < 3*g)
    (hbad : objective (fun i j => (armPrice k q (lengthSum L) i j : ℝ)) (used U) <
      (((L.card + ∑ i, q i) ⌈/⌉ k : ℕ) : ℝ))
    (hprice : ∀ i j, q i ⌈/⌉ k + q j ⌈/⌉ k ≤ 2 * armPrice k q (lengthSum L) i j)
    (hsum : (∑ i, q i ⌈/⌉ k) + 2 = (L.card + ∑ i, q i) ⌈/⌉ k) :
    4*k < L.card + 2*g ∧ L.card + 3 ≤ 3*g ∧ 4*k + 4 ≤ 5*g := by
  have hp : 0 < k := by omega
  have hs : ∀ S ∈ L, S.Nonempty ∧ S ≠ univ := fun S hS => (hm _ hS).1.proper
  obtain ⟨f,hcost,hzero⟩ := ceiling_zero_edges hu hn hp q L hs he hbad hprice hsum
  have hsep := complete_radius_sum hu f hcost r L (fun i => residueCharge k (q i)) hm hl hzero
    (three_terminal_sides hm hl hd)
  change L.card < 2 * ∑ i, residueCharge k (q i) at hsep
  have htotal : k * (∑ i, q i ⌈/⌉ k) = (∑ i, q i) + ∑ i, residueCharge k (q i) := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => ceiling_product hp
  have hper := hgap
  rw [← hsum,mul_add,htotal] at hper
  have htop : L.card + 3 ≤ 3*g := by
    by_contra! hle
    have h := top_split_charge hu hk r L q hm hl he g hgap hrem (by omega) hsmall hbad
    omega
  omega


#print axioms ceiling_gap_bound
end
end HalfCuts
