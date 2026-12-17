import TerminalChains

/-!
Component counts for `TerminalChains`.
Each vertex is in one component of `parts τ S`.
The proofs give the counts for `pairs τ S`, `free S univ`, `covered S`, and `len`.
-/

namespace TerminalChains
open Finset OddConditioning

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A vertex `u` is in `B` if and only if `part τ S u` is equal to `B`. -/
theorem mem_part_iff_eq {τ : V → V} {S : Finset (V × V)} {B : Finset V}
    (hB : B ∈ parts τ S) {u : V} : u ∈ B ↔ part τ S u = B := by
  obtain ⟨v, _, rfl⟩ := mem_image.mp hB
  constructor
  · intro hu
    exact part_eq.mpr ((linked_equiv τ S).symm (mem_part.mp hu))
  · intro h
    rw [← h]
    exact self_mem τ S u

private theorem sum_parts_inter {M : Type*} [AddCommMonoid M]
    (τ : V → V) (S : Finset (V × V)) (A : Finset V) (f : V → M) :
    ∑ B ∈ parts τ S, ∑ u ∈ B ∩ A, f u = ∑ u ∈ A, f u := by
  have hmaps : ∀ u ∈ A, part τ S u ∈ parts τ S := fun u _ => part_mem τ S u
  have hfib :=
    Finset.sum_fiberwise_of_maps_to (s := A) (t := parts τ S) (g := part τ S) hmaps f
  rw [← hfib]
  refine Finset.sum_congr rfl fun B hB => Finset.sum_congr ?_ fun _ _ => rfl
  ext u
  simp [mem_part_iff_eq hB, and_comm]

private theorem inter_free_univ (S : Finset (V × V)) (B : Finset V) :
    B ∩ free S univ = free S B := by
  ext u
  simp [free]

private theorem inter_tips_univ (τ : V → V) (B : Finset V) :
    B ∩ tips τ univ = tips τ B := by
  ext u
  simp [tips]

/-- The sum of `g` on `free S univ` is equal to the sum on all components in `parts τ S`. -/
theorem sum_free_parts (τ : V → V) (S : Finset (V × V)) (g : V → ℝ) :
    ∑ u ∈ free S univ, g u = ∑ B ∈ parts τ S, ∑ u ∈ free S B, g u := by
  rw [← sum_parts_inter τ S (free S univ) g]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [inter_free_univ]

/-- The sum of `B.card` on `parts τ S` is equal to `Fintype.card V`. -/
theorem sum_card_parts (τ : V → V) (S : Finset (V × V)) :
    ∑ B ∈ parts τ S, B.card = Fintype.card V := by
  have h := sum_parts_inter τ S (univ : Finset V) (fun _ => (1 : ℕ))
  simpa using h

/-- The sum of `(free S B).card` on `parts τ S` is equal to `(free S univ).card`. -/
theorem sum_card_free_parts (τ : V → V) (S : Finset (V × V)) :
    ∑ B ∈ parts τ S, (free S B).card = (free S univ).card := by
  have h := sum_parts_inter τ S (free S univ) (fun _ => (1 : ℕ))
  simpa [inter_free_univ] using h

/-- The sum of `(tips τ B).card` on `parts τ S` is equal to `(tips τ univ).card`. -/
theorem sum_card_tips_parts (τ : V → V) (S : Finset (V × V)) :
    ∑ B ∈ parts τ S, (tips τ B).card = (tips τ univ).card := by
  have h := sum_parts_inter τ S (tips τ univ) (fun _ => (1 : ℕ))
  simpa [inter_tips_univ] using h

private theorem pairs_subset_parts (τ : V → V) (S : Finset (V × V)) :
    pairs τ S ⊆ parts τ S :=
  filter_subset _ _

private theorem card_free_add_card_covered (S : Finset (V × V)) :
    (free S univ).card + (covered S).card = Fintype.card V := by
  simpa [free] using Finset.card_sdiff_add_card_eq_card (subset_univ (covered S))

/-- The count `(parts τ S \ pairs τ S).card` is equal to `3`. -/
theorem card_parts_sdiff_pairs
    {τ : V → V} {S : Finset (V × V)}
    (htips : (tips τ univ).card = 3)
    (hcomp : ∀ B ∈ parts τ S,
      (free S B).Nonempty ∧ (free S B).card + (tips τ B).card = 2 ∧
        B.card = 2 * len B + (free S B).card) :
    (parts τ S \ pairs τ S).card = 3 := by
  have hsplit :=
    Finset.sum_sdiff (pairs_subset_parts τ S) (f := fun B => (tips τ B).card)
  dsimp only at hsplit
  rw [sum_card_tips_parts, htips] at hsplit
  have hpairs : ∑ B ∈ pairs τ S, (tips τ B).card = 0 := by
    refine Finset.sum_eq_zero fun B hB => ?_
    have htip : tips τ B = ∅ := (mem_filter.mp hB).2
    simp [htip]
  have hsdiff :
      ∑ B ∈ parts τ S \ pairs τ S, (tips τ B).card = (parts τ S \ pairs τ S).card := by
    calc
      ∑ B ∈ parts τ S \ pairs τ S, (tips τ B).card
        = ∑ _B ∈ parts τ S \ pairs τ S, 1 := by
            refine Finset.sum_congr rfl fun B hB => ?_
            have hBparts : B ∈ parts τ S := (mem_sdiff.mp hB).1
            have hnot : B ∉ pairs τ S := (mem_sdiff.mp hB).2
            have htip_ne : tips τ B ≠ ∅ := fun h => hnot (mem_filter.mpr ⟨hBparts, h⟩)
            have htip_pos : 0 < (tips τ B).card := card_pos.mpr (nonempty_iff_ne_empty.mpr htip_ne)
            have hfree_pos : 0 < (free S B).card := card_pos.mpr (hcomp B hBparts).1
            have hsum := (hcomp B hBparts).2.1
            omega
      _ = (parts τ S \ pairs τ S).card := by simp
  omega

/-- The count `(free S univ).card` is equal to `2 * (pairs τ S).card + 3`. -/
theorem card_free_univ
    {τ : V → V} {S : Finset (V × V)}
    (htips : (tips τ univ).card = 3)
    (hcomp : ∀ B ∈ parts τ S,
      (free S B).Nonempty ∧ (free S B).card + (tips τ B).card = 2 ∧
        B.card = 2 * len B + (free S B).card) :
    (free S univ).card = 2 * (pairs τ S).card + 3 := by
  have hsplit :=
    Finset.sum_sdiff (pairs_subset_parts τ S) (f := fun B => (free S B).card)
  dsimp only at hsplit
  rw [sum_card_free_parts] at hsplit
  have hpairs : ∑ B ∈ pairs τ S, (free S B).card = 2 * (pairs τ S).card := by
    calc
      ∑ B ∈ pairs τ S, (free S B).card
        = ∑ _B ∈ pairs τ S, 2 := by
            refine Finset.sum_congr rfl fun B hB => ?_
            have hBparts : B ∈ parts τ S := (mem_filter.mp hB).1
            have htip : tips τ B = ∅ := (mem_filter.mp hB).2
            have hsum := (hcomp B hBparts).2.1
            rw [htip, card_empty] at hsum
            omega
      _ = 2 * (pairs τ S).card := by simp [mul_comm]
  have hsdiff :
      ∑ B ∈ parts τ S \ pairs τ S, (free S B).card = (parts τ S \ pairs τ S).card := by
    calc
      ∑ B ∈ parts τ S \ pairs τ S, (free S B).card
        = ∑ _B ∈ parts τ S \ pairs τ S, 1 := by
            refine Finset.sum_congr rfl fun B hB => ?_
            have hBparts : B ∈ parts τ S := (mem_sdiff.mp hB).1
            have hnot : B ∉ pairs τ S := (mem_sdiff.mp hB).2
            have htip_ne : tips τ B ≠ ∅ := fun h => hnot (mem_filter.mpr ⟨hBparts, h⟩)
            have htip_pos : 0 < (tips τ B).card := card_pos.mpr (nonempty_iff_ne_empty.mpr htip_ne)
            have hfree_pos : 0 < (free S B).card := card_pos.mpr (hcomp B hBparts).1
            have hsum := (hcomp B hBparts).2.1
            omega
      _ = (parts τ S \ pairs τ S).card := by simp
  have hthree := card_parts_sdiff_pairs htips hcomp
  omega

/-- The sum of `(pairs τ S).card` and `(covered S).card / 2` is equal to `p`. -/
theorem card_pairs_add_half_covered
    {τ : V → V} {S : Finset (V × V)} {p : ℕ}
    (htips : (tips τ univ).card = 3)
    (hV : Fintype.card V = 2 * p + 3)
    (hcomp : ∀ B ∈ parts τ S,
      (free S B).Nonempty ∧ (free S B).card + (tips τ B).card = 2 ∧
        B.card = 2 * len B + (free S B).card) :
    (pairs τ S).card + (covered S).card / 2 = p := by
  have hfree := card_free_univ htips hcomp
  have hcov := card_free_add_card_covered S
  omega

/-- The value `2 * (∑ B ∈ parts τ S, len B)` is equal to `(covered S).card`. -/
theorem two_mul_sum_len_parts
    {τ : V → V} {S : Finset (V × V)}
    (hcomp : ∀ B ∈ parts τ S,
      (free S B).Nonempty ∧ (free S B).card + (tips τ B).card = 2 ∧
        B.card = 2 * len B + (free S B).card) :
    2 * (∑ B ∈ parts τ S, len B) = (covered S).card := by
  have hsum :
      ∑ B ∈ parts τ S, B.card =
        2 * (∑ B ∈ parts τ S, len B) + ∑ B ∈ parts τ S, (free S B).card := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun B hB => (hcomp B hB).2.2
  rw [sum_card_parts, sum_card_free_parts] at hsum
  have hcov := card_free_add_card_covered S
  omega

/-- The sum of `len` on `pairs τ S` is less than or equal to `S.card`. -/
theorem sum_len_pairs_le_card
    {τ : V → V} {S : Finset (V × V)}
    (hcomp : ∀ B ∈ parts τ S,
      (free S B).Nonempty ∧ (free S B).card + (tips τ B).card = 2 ∧
        B.card = 2 * len B + (free S B).card) :
    (∑ B ∈ pairs τ S, len B) ≤ S.card := by
  have hsub : ∑ B ∈ pairs τ S, len B ≤ ∑ B ∈ parts τ S, len B :=
    Finset.sum_le_sum_of_subset (pairs_subset_parts τ S)
  have hlen := two_mul_sum_len_parts hcomp
  have hcov := covered_card_le S
  omega

#print axioms card_parts_sdiff_pairs
#print axioms card_free_univ
#print axioms card_pairs_add_half_covered
#print axioms sum_len_pairs_le_card
#print axioms sum_free_parts

end TerminalChains
