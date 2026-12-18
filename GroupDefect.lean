import QuartetData
import QuartetNecessity
import QuartetSolver
import DefectPacking

/-!
Executable lower bounds on the global quartet defect from disjoint city groups.

This file applies to a full strict hierarchy with one global dirty set `D`.
Each tree side `A` obeys `StrictOn q Dᶜ A`.
This bound does not apply to a single cut alone.
The test examines only the supplied groups and their `(b + 1)`-subsets.
-/

namespace TourDecomposition.GroupDefect

open Finset TourDecomposition.Quartet

/-- The result is `true` if each `(b + 1)`-subset of `G` fails `Quartet.Good q`. -/
def groupBad {V : Type*} [DecidableEq V] (q : V → V → ℚ) (G : Finset V) (b : ℕ) : Bool :=
  @decide (∀ A ∈ G.powersetCard (b + 1), ¬ Good q A) Finset.decidableDforallFinset

/-- Check pairwise disjointness and `groupBad` for each group. -/
def checkGroups {V : Type*} [DecidableEq V] (q : V → V → ℚ) (gs : List (Finset V × ℕ)) : Bool :=
  decide (gs.Pairwise fun p r => Disjoint p.1 r.1) && gs.all (fun p => groupBad q p.1 p.2)

/-- Add `G.card - b` across all groups in `gs`. -/
def defectLowerBound {V : Type*} (gs : List (Finset V × ℕ)) : ℕ :=
  (gs.map fun p => p.1.card - p.2).sum

/-- Give the sum of the bounds if the check succeeds. -/
def certifyGroups {V : Type*} [DecidableEq V] (q : V → V → ℚ) (gs : List (Finset V × ℕ)) : Option ℕ :=
  if checkGroups q gs then some (defectLowerBound gs) else none

section Generic
variable {V : Type*} [DecidableEq V]

theorem groupBad_iff (q : V → V → ℚ) (G : Finset V) (b : ℕ) :
    groupBad q G b = true ↔ ∀ A ∈ G.powersetCard (b + 1), ¬ Good q A := by simp [groupBad]

theorem checkGroups_iff (q : V → V → ℚ) (gs : List (Finset V × ℕ)) :
    checkGroups q gs = true ↔
      gs.Pairwise (fun p₁ p₂ => Disjoint p₁.1 p₂.1) ∧
        ∀ p ∈ gs, ∀ A ∈ p.1.powersetCard (p.2 + 1), ¬ Good q A := by
  simp [checkGroups, Bool.and_eq_true, List.all_eq_true, groupBad_iff]

theorem certifyGroups_eq_some_iff (q : V → V → ℚ) (gs : List (Finset V × ℕ)) (k : ℕ) :
    certifyGroups q gs = some k ↔ checkGroups q gs = true ∧ defectLowerBound gs = k := by
  unfold certifyGroups; by_cases h : checkGroups q gs <;> simp [h]

/-- Heredity limits the clean cities in `G` to at most `b`. -/
theorem card_inter_le_of_groupBad {q : V → V → ℚ} {G S : Finset V} {b : ℕ}
    (hbad : groupBad q G b = true) (hgood : Good q S) : (G ∩ S).card ≤ b := by
  by_contra hlt
  obtain ⟨A, hAS, hcard⟩ := exists_subset_card_eq (by omega : b + 1 ≤ (G ∩ S).card)
  have hnot := (groupBad_iff q G b).mp hbad A
    (mem_powersetCard.mpr ⟨hAS.trans inter_subset_left, hcard⟩)
  exact hnot (hgood.subset (hAS.trans inter_subset_right))

/-- If `G \ D` satisfies `Quartet.Good q`, then `D` contains `G.card - b` or more cities of `G`. -/
theorem group_defect_le_inter {q : V → V → ℚ} {G D : Finset V} {b : ℕ}
    (hbad : groupBad q G b = true) (hgood : Good q (G \ D)) : G.card - b ≤ (G ∩ D).card := by
  have hclean : (G \ D).card ≤ b := by
    have h := card_inter_le_of_groupBad hbad hgood
    rwa [inter_eq_right.mpr sdiff_subset] at h
  have hpart := card_sdiff_add_card_inter G D; omega

private theorem sum_inter_le_card {gs : List (Finset V × ℕ)} {D : Finset V}
    (hpair : gs.Pairwise (fun p₁ p₂ => Disjoint p₁.1 p₂.1)) :
    (gs.map fun p => (p.1 ∩ D).card).sum ≤ D.card := by
  induction gs generalizing D with
  | nil => simp
  | cons p rest ih =>
      rcases p with ⟨G, b⟩
      rw [List.pairwise_cons] at hpair
      have hrest : (rest.map fun r => (r.1 ∩ D).card) =
          rest.map fun r => (r.1 ∩ (D \ G)).card := by
        refine List.map_congr_left fun r hr => congrArg Finset.card ?_
        ext x; simp only [mem_inter, mem_sdiff]
        exact ⟨fun ⟨hR, hD⟩ => ⟨hR, hD, fun hG => Finset.disjoint_left.mp (hpair.1 r hr) hG hR⟩,
          fun ⟨hR, hD, _⟩ => ⟨hR, hD⟩⟩
      have hih := ih (D := D \ G) hpair.2
      simp only [List.map_cons, List.sum_cons]; rw [hrest]
      have hsplit : (D \ G).card + (G ∩ D).card = D.card := by
        rw [inter_comm]; exact card_sdiff_add_card_inter D G
      omega

private theorem defectLowerBound_le_sum_inter {gs : List (Finset V × ℕ)} {D : Finset V}
    (hle : ∀ p ∈ gs, p.1.card - p.2 ≤ (p.1 ∩ D).card) :
    defectLowerBound gs ≤ (gs.map fun p => (p.1 ∩ D).card).sum := by
  induction gs with
  | nil => simp [defectLowerBound]
  | cons p rest ih =>
      simp only [defectLowerBound, List.map_cons, List.sum_cons] at ih ⊢
      have h1 := hle p List.mem_cons_self
      have h2 := ih fun r hr => hle r (List.mem_cons_of_mem p hr)
      omega

/-- Each clean remainder `G \ D` gives a lower bound on the size of `D`. -/
theorem defectLowerBound_le_of_good_sdiff {q : V → V → ℚ}
    {gs : List (Finset V × ℕ)} {D : Finset V}
    (hcheck : checkGroups q gs = true) (hgood : ∀ p ∈ gs, Good q (p.1 \ D)) :
    defectLowerBound gs ≤ D.card := by
  obtain ⟨hpair, hbad⟩ := (checkGroups_iff q gs).mp hcheck
  refine (defectLowerBound_le_sum_inter ?_).trans (sum_inter_le_card hpair)
  exact fun p hp => group_defect_le_inter ((groupBad_iff q p.1 p.2).mpr (hbad p hp)) (hgood p hp)

/-- The group bound applies if the complement of `D` satisfies `Quartet.Good q`. -/
theorem defectLowerBound_le_of_good_compl [Fintype V] {q : V → V → ℚ}
    {gs : List (Finset V × ℕ)} {D : Finset V}
    (hcheck : checkGroups q gs = true) (hgood : Good q Dᶜ) :
    defectLowerBound gs ≤ D.card :=
  defectLowerBound_le_of_good_sdiff hcheck fun _ _ =>
    hgood.subset fun _ hx => mem_compl.mpr (mem_sdiff.mp hx).2

/-- A full strict hierarchy has `defectLowerBound gs` or more dirty cities in its global set `D`. -/
theorem defectLowerBound_le_of_strict_tree [Fintype V] {q : V → V → ℚ}
    (hs : ∀ a b, q a b = q b a) {gs : List (Finset V × ℕ)} {D : Finset V}
    {t : TreeBalance.BinTree V} (hcheck : checkGroups q gs = true)
    (ht : t.DisjointSubtrees) (hu : t.leaves = univ)
    (hstrict : ∀ A ∈ t.sides, StrictOn q Dᶜ A) : defectLowerBound gs ≤ D.card :=
  defectLowerBound_le_of_good_compl hcheck (good_of_tree hs ht hu hstrict)

/-- A certificate from `certifyGroups` bounds the global dirty set of a full strict hierarchy. -/
theorem certifyGroups_le_of_strict_tree [Fintype V] {q : V → V → ℚ}
    (hs : ∀ a b, q a b = q b a) {gs : List (Finset V × ℕ)} {D : Finset V}
    {t : TreeBalance.BinTree V} {k : ℕ} (hcert : certifyGroups q gs = some k)
    (ht : t.DisjointSubtrees) (hu : t.leaves = univ)
    (hstrict : ∀ A ∈ t.sides, StrictOn q Dᶜ A) : k ≤ D.card := by
  obtain ⟨hcheck, rfl⟩ := (certifyGroups_eq_some_iff q gs k).mp hcert
  exact defectLowerBound_le_of_strict_tree hs hcheck ht hu hstrict
end Generic

section LinearOrdered
variable {V : Type*} [LinearOrder V] [Fintype V]

/-- A valid group list bounds `(Quartet.exceptions q).card` from below. -/
theorem defectLowerBound_le_exceptions {q : V → V → ℚ} {gs : List (Finset V × ℕ)}
    (hcheck : checkGroups q gs = true) : defectLowerBound gs ≤ (Quartet.exceptions q).card :=
  defectLowerBound_le_of_good_compl hcheck (Quartet.exceptions_spec q).1

/-- A certificate from `certifyGroups` bounds `(Quartet.exceptions q).card` from below. -/
theorem certifyGroups_le_exceptions {q : V → V → ℚ} {gs : List (Finset V × ℕ)} {k : ℕ}
    (hcert : certifyGroups q gs = some k) : k ≤ (Quartet.exceptions q).card := by
  obtain ⟨hcheck, rfl⟩ := (certifyGroups_eq_some_iff q gs k).mp hcert
  exact defectLowerBound_le_exceptions hcheck

/-- A pairwise disjoint family of bad sets bounds `(Quartet.exceptions q).card`
through `DefectPacking.pairwise_card_le_of_hits`. -/
theorem disjoint_bad_card_le_exceptions {q : V → V → ℚ} {F : Finset (Finset V)}
    (hpair : ((F : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id)
    (hbad : ∀ G ∈ F, ¬ Good q G) : F.card ≤ (Quartet.exceptions q).card := by
  apply DefectPacking.pairwise_card_le_of_hits hpair
  intro G hG; by_contra hmiss; push_neg at hmiss
  exact hbad G hG ((Quartet.exceptions_spec q).1.subset fun _ hx => mem_compl.mpr (hmiss _ hx))
end LinearOrdered

section Example
/-- Symmetric cost on ten cities with a five-cycle on `0..4` and unit costs on `5..9`. -/
private def exampleCost (i j : Fin 10) : ℚ :=
  if i = j then 0
  else if i.val < 5 ∧ j.val < 5 then
    if (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val then 1 else 2
  else if 5 ≤ i.val ∧ 5 ≤ j.val then 1
  else 10

private def exampleGroups : List (Finset (Fin 10) × ℕ) :=
  [({0, 1, 2, 3, 4}, 4), ({5, 6, 7, 8, 9}, 3)]

#guard checkGroups exampleCost exampleGroups = true
#guard certifyGroups exampleCost exampleGroups = some 3
#guard checkGroups exampleCost [({0, 1, 2, 3, 4}, 3)] = false
#guard checkGroups exampleCost [({0, 1, 2, 3, 4}, 4), ({4, 5, 6, 7, 8}, 3)] = false
end Example

#print axioms card_inter_le_of_groupBad
#print axioms group_defect_le_inter
#print axioms defectLowerBound_le_of_good_sdiff
#print axioms defectLowerBound_le_of_good_compl
#print axioms defectLowerBound_le_of_strict_tree
#print axioms defectLowerBound_le_exceptions
#print axioms certifyGroups_le_of_strict_tree
#print axioms certifyGroups_le_exceptions
#print axioms disjoint_bad_card_le_exceptions

end TourDecomposition.GroupDefect
