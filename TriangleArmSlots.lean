import TriangleArmLaw
import TrianglePatternPorts

/-!
# Assign the gaps of a triangle pattern to individual rows

Extend each set of compulsory gaps to the required size. The two extensions
must stay disjoint. Reserve the other rows for the interior steps.
-/

namespace RailBridge.Subdivision

open Finset

variable {I : Type} [DecidableEq I]
  {L : I → ℕ} {R : Equiv.Perm (I × Bool)} {m budget : ℕ}

/-- A port in W has a positive arm. Its count depends on rail parity. -/
def armStep (D : Finset I) (W : Finset (I × Bool)) (p : I × Bool) : ℕ :=
  if p ∈ W then if p.1 ∈ D then 2 else 1 else 0

private theorem gap_sets (U P Q : Finset (Fin m)) (s k : ℕ)
    (hp : P ⊆ U) (hq : Q ⊆ U) (h : Disjoint P Q)
    (hs : k + max s P.card + max s Q.card ≤ U.card) :
    ∃ Z : Bool → Finset (Fin m), P ⊆ Z false ∧ Q ⊆ Z true ∧
      (∀ b, Z b ⊆ U) ∧ Disjoint (Z false) (Z true) ∧
      (∀ b, s ≤ (Z b).card) ∧ k ≤ (U \ (Z false ∪ Z true)).card := by
  have hx : P ⊆ U \ Q := fun j hj => mem_sdiff.mpr ⟨hp hj, disjoint_left.mp h hj⟩
  obtain ⟨X, hpx, hxu, hxcard⟩ := exists_subsuperset_card_eq hx
    (le_max_right s P.card) (by rw [card_sdiff hq]; omega)
  have hx' : X ⊆ U := hxu.trans sdiff_subset
  have hy : Q ⊆ U \ X := fun j hj => mem_sdiff.mpr
    ⟨hq hj, fun hjx => (mem_sdiff.mp (hxu hjx)).2 hj⟩
  obtain ⟨Y, hqy, hyu, hycard⟩ := exists_subsuperset_card_eq hy
    (le_max_right s Q.card) (by rw [card_sdiff hx']; omega)
  have hy' : Y ⊆ U := hyu.trans sdiff_subset
  have hd : Disjoint X Y := disjoint_left.mpr fun _ hj hk =>
    (mem_sdiff.mp (hyu hk)).2 hj
  refine ⟨fun b => if b then Y else X, hpx, hqy, ?_, hd, ?_, ?_⟩
  · intro b
    cases b
    · exact hx'
    exact hy'
  · intro b
    cases b <;> simp [hxcard, hycard]
  change k ≤ (U \ (X ∪ Y)).card
  rw [card_sdiff (union_subset hx' hy'), card_union_of_disjoint hd]
  omega

private theorem rail_slots (D F : Fin m → Finset I) (A : Fin m → Finset (I × Bool))
    (h : ∀ j, TrianglePattern R (D j) (A j) (F j)) (i : I)
    (hs : ∃ s, m + (univ.filter fun j => i ∈ D j).card ≤ budget + 2 * s ∧
      L i * s + max s (univ.filter fun j => (i,false) ∉ A j).card +
      max s (univ.filter fun j => (i,true) ∉ A j).card +
      (univ.filter fun j => i ∈ F j).card ≤ (univ.filter fun j => i ∈ D j).card) :
    ∃ (Z : Bool → Finset (Fin m)) (s : ℕ),
      (∀ j b, (i,b) ∉ A j → j ∈ Z b) ∧
      (∀ j b, j ∈ Z b → i ∈ D j ∧ i ∉ F j) ∧ Disjoint (Z false) (Z true) ∧
      (∀ b, s ≤ (Z b).card) ∧ m + (univ.filter fun j => i ∈ D j).card ≤ budget + 2 * s ∧
      L i * s ≤ ((univ.filter fun j => i ∈ D j ∧ i ∉ F j) \ (Z false ∪ Z true)).card := by
  let d := univ.filter fun j => i ∈ D j
  let f := univ.filter fun j => i ∈ F j
  let u := univ.filter fun j => i ∈ D j ∧ i ∉ F j
  let p := fun b => univ.filter fun j => (i,b) ∉ A j
  have hu : u.card + f.card = d.card := by
    have hu' : u = d \ f := by ext; simp [u, d, f]
    rw [hu', card_sdiff_add_card_eq_card]
    exact monotone_filter_right _ fun j hj => ((h j).full i hj).1
  have hp (b) : p b ⊆ u := by
    intro j hj
    have hne := (mem_filter.mp hj).2
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · by_contra ho
      have hh := (h j).odd i ho
      cases b
      · exact hne hh.1
      exact hne hh.2
    intro hf
    have hh := ((h j).full i hf).2
    cases b
    · exact hne hh.1
    exact hne hh.2
  have hd : Disjoint (p false) (p true) := by
    apply disjoint_left.mpr
    intro j hl hr
    exact ((h j).cover i).elim (mem_filter.mp hl).2 (mem_filter.mp hr).2
  obtain ⟨s, hs, hc⟩ := hs
  have hk : L i * s + max s (p false).card + max s (p true).card ≤ u.card := by
    apply Nat.le_of_add_le_add_right (b := f.card)
    rw [hu]
    exact hc
  obtain ⟨Z, hl, hr, hz, hd', hcard, hsteps⟩ :=
    gap_sets u (p false) (p true) s _ (hp false) (hp true) hd hk
  refine ⟨Z, s, ?_, fun j b hj => (mem_filter.mp (hz b hj)).2, hd', hcard, hs, hsteps⟩
  intro j b hj
  cases b
  · exact hl (mem_filter.mpr ⟨mem_univ _, hj⟩)
  exact hr (mem_filter.mpr ⟨mem_univ _, hj⟩)

variable [Fintype I]

/-- In each row W lists the ports with a positive arm. The odd rails and
the full even rails keep their two arms. -/
theorem TriangleArmLaw.slots (h : TriangleArmLaw L R m budget) :
    ∃ (D : Fin m → Finset I) (A W : Fin m → Finset (I × Bool)) (F : Fin m → Finset I),
      (∀ j, TrianglePattern R (D j) (A j) (F j)) ∧
      (∀ j, W j ⊆ A j) ∧
      (∀ j i, (i,false) ∈ W j ∨ (i,true) ∈ W j) ∧
      (∀ j i, i ∉ D j ∨ i ∈ F j → (i,false) ∈ W j ∧ (i,true) ∈ W j) ∧
      (∀ p, (∑ j, armStep (D j) (W j) p) ≤ budget) ∧
      let a := fun j => patternBase (D j) (W j) (F j)
      ∀ i, ∃ t, L i * t ≤ (univ.filter fun j => a j i = 0).card ∧
        (∑ j, if a j i = 0 then 2 else a j i) ≤ budget + 2 * t := by
  obtain ⟨D, A, F, hp, hs⟩ := h
  choose Z s hz using fun i => rail_slots (L := L) D F A hp i (hs i)
  let W := fun j => univ.filter fun p : I × Bool => j ∉ Z p.1 p.2
  have hw (j i b) : (i,b) ∈ W j ↔ j ∉ Z i b := by simp [W]
  have keep (j i) (h : i ∉ D j ∨ i ∈ F j) (b) : (i,b) ∈ W j := by
    refine (hw j i b).mpr fun hj => ?_
    have hh := (hz i).2.1 j b hj
    exact h.elim (fun hn => hn hh.1) hh.2
  refine ⟨D, A, W, F, hp, ?_, ?_, fun j i h => ⟨keep j i h _, keep j i h _⟩, ?_, ?_⟩
  · rintro j ⟨i, b⟩ hj
    by_contra hn
    exact (hw _ _ _).mp hj ((hz i).1 j b hn)
  · intro j i
    rw [hw, hw]
    by_cases hj : j ∈ Z i false
    · exact Or.inr (disjoint_left.mp (hz i).2.2.1 hj)
    exact Or.inl hj
  · rintro ⟨i, b⟩
    have eq (j) : armStep (D j) (W j) (i,b) + 2 * (if j ∈ Z i b then 1 else 0) =
        1 + if i ∈ D j then 1 else 0 := by
      by_cases hj : j ∈ Z i b
      · simp [armStep, hw, hj, ((hz i).2.1 _ _ hj).1]
      simp only [armStep, hw, hj, not_false_eq_true, ↓reduceIte]
      split_ifs <;> decide
    have hh := sum_congr (s₁ := (univ : Finset (Fin m))) rfl
      (fun j _ => eq j)
    simp only [sum_add_distrib, ← mul_sum, filter_mem_eq_inter, univ_inter, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, ← card_filter] at hh
    have h0 := (hz i).2.2.2.1 b
    have h1 := (hz i).2.2.2.2.1
    omega
  intro a i
  refine ⟨s i, (hz i).2.2.2.2.2.trans (card_le_card ?_), ?_⟩
  · intro j hj
    obtain ⟨hl, hr⟩ := mem_sdiff.mp hj
    obtain ⟨hd, hf⟩ := (mem_filter.mp hl).2
    have h0 : j ∉ Z i false := fun h => hr (mem_union_left _ h)
    have h1 : j ∉ Z i true := fun h => hr (mem_union_right _ h)
    simp [a, patternBase, hd, hf, hw, h0, h1]
  apply le_trans _ (hz i).2.2.2.2.1
  have eq (j) : (if a j i = 0 then 2 else a j i) =
      1 + if i ∈ D j then 1 else 0 := by
    simp only [a, patternBase]
    split_ifs <;> first | decide | tauto
  simp only [eq, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one, ← card_filter, le_refl]

#print axioms TriangleArmLaw.slots

end RailBridge.Subdivision
