import TreeCoverage
import TreeDegree
import Mathlib.Combinatorics.Pigeonhole

/-!
# A limit on certificates with three trees

A color class of size s in a clique with edge multiplicity m has m s (s - 1) / 2 edges.
Three trees supply at most 3 (s - 1) edges in the class.
This limits the tree certificate. The tour bound can hold by other constructions.
-/

namespace RailBridge

open Finset

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (d : V → I × I)
    (hl : ∀ v, (d v).1 ≠ (d v).2)
    (C : Finset I) (m : ℕ)
    (hm : ∀ i ∈ C, ∀ j ∈ C, i ≠ j →
      m ≤ (univ.filter fun v => ((d v).1 = i ∧ (d v).2 = j) ∨
        ((d v).1 = j ∧ (d v).2 = i)).card)

omit [DecidableEq V] [Fintype I] in
include hm in
private theorem clique_degree (S : Finset I) (hsub : S ⊆ C)
    (E : Finset V) (hE : ∀ v, (d v).1 ∈ S → (d v).2 ∈ S → v ∈ E) (i) (hi : i ∈ S) :
    (S.card - 1) * m ≤ (E.filter fun v => (d v).1 = i ∨ (d v).2 = i).card := by
  let A := E.filter fun v => (d v).1 = i ∨ (d v).2 = i
  have hh (j) (hj : j ∈ S.erase i) : m ≤ (A.filter fun v => otherEnd d i v = j).card := by
    obtain ⟨hne,hj'⟩ := mem_erase.mp hj
    apply (hm i (hsub hi) j (hsub hj') hne.symm).trans
    apply card_le_card
    intro v hv
    have hinc : (d v).1 ∈ S ∧ (d v).2 ∈ S := by
      rcases (mem_filter.mp hv).2 with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> simp [h₁,h₂,hi,hj']
    have hmem := hE v hinc.1 hinc.2
    rcases (mem_filter.mp hv).2 with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
      simp [A,hmem,otherEnd,h₁,h₂,hne]
  have hsum := sum_le_sum hh
  rw [sum_const,smul_eq_mul,card_erase_of_mem hi,sum_card_fiberwise_eq_card_filter] at hsum
  exact hsum.trans (card_filter_le _ _)

include hl hm in
theorem clique_no_tree_cover (L : ℕ) (hL : 1 ≤ L) (hmL : 6 < (L + 1) * m)
    (hC : 3 * L < C.card) (color : I → Fin 3) :
    let H := univ.filter fun v => color (d v).1 = color (d v).2
    ¬ ∃ W : Fin 3 → Finset V, (∀ s, Connected d (W s)) ∧
      (∀ s, ∀ P ⊆ W s, Connected d P → W s ⊆ P) ∧ (∀ v, ∃ s, v ∉ W s) ∧
      (∀ v ∈ H, ∃ s, v ∈ W s) := by
  intro H hp
  obtain ⟨z,_,hz⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := C) (t := univ) (f := color) (fun _ _ => mem_univ _) (by simpa using hC)
  let S := C.filter fun i => color i = z
  change L < S.card at hz
  have hs := card_pos.mp (show 0 < S.card by omega)
  haveI : Nonempty I := ⟨hs.choose⟩
  have hall : Connected d univ := connected_mono (hp.choose_spec.1 0) (subset_univ _)
  have hu := ((tree_cover_iff d hall H).mpr hp).2 S hs
  let E := H.filter fun v => (d v).1 ∈ S ∧ (d v).2 ∈ S
  have he (v) (h₁ : (d v).1 ∈ S) (h₂ : (d v).2 ∈ S) : v ∈ E :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      (mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm⟩,h₁,h₂⟩
  have hsum := sum_le_sum (clique_degree d C m hm S (filter_subset _ _) E he)
  rw [sum_const,smul_eq_mul,internal_twice d hl S E (fun _ h => (mem_filter.mp h).2)] at hsum
  change E.card + 3 ≤ _ at hu
  have hle : S.card * m ≤ 6 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < S.card - 1 by omega)
    rw [mul_assoc,mul_comm m]
    omega
  exact (not_lt_of_ge ((Nat.mul_le_mul_right m hz).trans hle)) hmL

#print axioms clique_no_tree_cover

end RailBridge
