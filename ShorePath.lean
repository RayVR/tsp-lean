import ParityShore
import SupportCycles

/-!
# A fractional path in a shore

A zero-price dummy vertex changes the shore toughness bound into the separator
condition for a fractional Hamiltonian cycle.
-/

namespace FractionalCuts.TripleWeights

open Finset

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {U : V → V → V → ℝ}

/-- Add a zero-price vertex to a cost on a subtype. -/
def dummyShoreCost (f : V → V → ℕ) (A : Finset V) :
    Option ↑A → Option ↑A → ℕ
  | some a, some b => f a b
  | _, _ => 0

/-- A low-price shore has a fractional zero-price cycle after one dummy is added. -/
theorem exists_dummy_shore_cycle
    (hu : TripleWeights U) (f : V → V → ℕ)
    (hfs : ∀ a b, f a b = f b a)
    (A : Finset V) (hA : A.Nonempty) (hAp : A ≠ univ) (hcard : 2 ≤ A.card)
    (hbudget : cutWeight (used U) A +
      2 * objective (fun a b => (f a b : ℝ)) (used U) < 4) :
    ∃ x : Option ↑A → Option ↑A → ℝ,
      SubtourFeasible x ∧
      objective (fun a b => (dummyShoreCost f A a b : ℝ)) x = 0 ∧
      ∀ a b, 0 < dummyShoreCost f A a b → x a b = 0 := by
  let W := Option ↑A
  have hn : 3 ≤ Fintype.card W := by
    dsimp [W]
    rw [Fintype.card_option, Fintype.card_coe]
    omega
  have hs : ∀ a b : W,
      dummyShoreCost f A a b = dummyShoreCost f A b a := by
    intro a b
    cases a <;> cases b <;> simp [dummyShoreCost, hfs]
  apply HalfCuts.separator_cycle hn (dummyShoreCost f A) hs
  intro J _ hJ B hne hdisj hcost
  letI : DecidableEq J := Classical.decEq J
  have hnone (j : J) : (none : W) ∉ B j := by
    intro hj
    obtain ⟨k, hkj⟩ :=
      Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card J) j
    obtain ⟨z, hz⟩ := hne k
    have hp := hcost j k hkj.symm none hj z hz
    cases z <;> simp [dummyShoreCost] at hp
  let base : ↑A := ⟨Classical.choose hA, Classical.choose_spec hA⟩
  let value : W → V := fun z => (z.getD base).val
  let P : J → Finset V := fun j => (B j).image value
  have hvalue_some (a : ↑A) : value (some a) = a.val := by simp [value]
  have hcardP (j : J) : (P j).card = (B j).card := by
    unfold P
    rw [card_image_iff]
    intro z hz z' hz' he
    cases z with
    | none => exact (hnone j hz).elim
    | some a =>
        cases z' with
        | none => exact (hnone j hz').elim
        | some b =>
            simp only [hvalue_some] at he
            exact congrArg some (Subtype.ext he)
  have hneP (j : J) : (P j).Nonempty := by
    obtain ⟨z, hz⟩ := hne j
    cases z with
    | none => exact (hnone j hz).elim
    | some a => exact ⟨a.val, mem_image.mpr ⟨some a, hz, hvalue_some a⟩⟩
  have hsubP (j : J) : P j ⊆ A := by
    intro v hv
    obtain ⟨z, _, hz⟩ := mem_image.mp hv
    rw [← hz]
    exact (z.getD base).property
  have hdisjP : ∀ i j, i ≠ j → Disjoint (P i) (P j) := by
    intro i j hij
    apply disjoint_left.mpr
    intro v hvi hvj
    obtain ⟨zi, hzi, hi⟩ := mem_image.mp hvi
    obtain ⟨zj, hzj, hj⟩ := mem_image.mp hvj
    have hz : zi = zj := by
      cases zi with
      | none => exact (hnone i hzi).elim
      | some a =>
          cases zj with
          | none => exact (hnone j hzj).elim
          | some b =>
              simp only [hvalue_some] at hi hj
              exact congrArg some (Subtype.ext (hi.trans hj.symm))
    exact (Finset.disjoint_left.mp (hdisj i j hij)) hzi (hz ▸ hzj)
  have hcostP : ∀ i j, i ≠ j → ∀ a ∈ P i, ∀ b ∈ P j, 0 < f a b := by
    intro i j hij a hai b hbj
    obtain ⟨zi, hzi, hi⟩ := mem_image.mp hai
    obtain ⟨zj, hzj, hj⟩ := mem_image.mp hbj
    have hp := hcost i j hij zi hzi zj hzj
    cases zi with
    | none => exact (hnone i hzi).elim
    | some ai =>
        cases zj with
        | none => exact (hnone j hzj).elim
        | some bj =>
            simp only [hvalue_some] at hi hj
            simpa [dummyShoreCost, ← hi, ← hj] using hp
  let T := univ.biUnion P
  let S := A \ T
  have hTsub : T ⊆ A := by
    intro v hv
    obtain ⟨j, _, hvj⟩ := mem_biUnion.mp hv
    exact hsubP j hvj
  have hSA : S ⊆ A := sdiff_subset
  have hparts (v : V) : v ∈ A \ S ↔ ∃ j, v ∈ P j := by
    have hmemT : v ∈ T ↔ ∃ j, v ∈ P j := by
      simp [T]
    constructor
    · intro hv
      obtain ⟨hvA, hn⟩ := mem_sdiff.mp hv
      apply hmemT.mp
      by_contra hvT
      exact hn (mem_sdiff.mpr ⟨hvA, hvT⟩)
    · intro h
      have hvT := hmemT.mpr h
      exact mem_sdiff.mpr ⟨hTsub hvT, fun hs => (mem_sdiff.mp hs).2 hvT⟩
  have htough := shore_component_bound hu f A S hA hAp hSA hJ P
    hneP hdisjP hparts hcostP hbudget
  have hpair : ((univ : Finset J) : Set J).PairwiseDisjoint P := by
    intro i _ j _ hij
    exact hdisjP i j hij
  have hcardT : T.card = ∑ j, (P j).card := by
    dsimp [T]
    rw [card_biUnion hpair]
  have hsum : ∑ j, (P j).card = ∑ j, (B j).card := by
    apply sum_congr rfl
    intro j _
    exact hcardP j
  have hcardS : S.card = A.card - T.card := by
    dsimp [S]
    exact card_sdiff hTsub
  have hW : Fintype.card W = A.card + 1 := by
    dsimp [W]
    rw [Fintype.card_option, Fintype.card_coe]
  have hcardTA : T.card ≤ A.card := card_le_card hTsub
  rw [hW, ← hsum, ← hcardT]
  omega

#print axioms exists_dummy_shore_cycle

end
end FractionalCuts.TripleWeights
