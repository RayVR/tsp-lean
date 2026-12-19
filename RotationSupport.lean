import GraphRepresentation
import Mathlib.Data.Sym.Sym2

/-!
# Support properties of half-integral rotations

The symmetric objective identity determines each rotation edge. Each edge has weight one half. All unordered edges are distinct.
-/

namespace RailBridge

open Finset FractionalCuts CutObjectives

noncomputable section

theorem rotation_cut {V : Type} [Fintype V] [DecidableEq V]
    {y : V → V → ℝ} (hy : SubtourFeasible y)
    (R : Equiv.Perm (V × Bool))
    (hvalue : ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) →
      objective c y = (∑ p, c p.1 (R p).1) / 2)
    (g : V → Bool) (hg : PathSubtour.Nonconstant g) :
    4 ≤ (univ.filter fun p : V × Bool ↦ g p.1 ≠ g (R p).1).card := by
  let S := univ.filter fun i ↦ g i = true
  have hSne : S.Nonempty := by
    obtain ⟨i, j, hij⟩ := hg
    by_cases hi : g i = true
    · exact ⟨i, by simp [S, hi]⟩
    · have hj : g j = true := by
        cases hgi : g i <;> cases hgj : g j <;> simp_all
      exact ⟨j, by simp [S, hj]⟩
  have hSproper : S ≠ univ := by
    intro h
    obtain ⟨i, j, hij⟩ := hg
    have hi : g i = true := by
      have : i ∈ S := by rw [h]; exact mem_univ i
      simpa [S] using this
    have hj : g j = true := by
      have : j ∈ S := by rw [h]; exact mem_univ j
      simpa [S] using this
    exact hij (hi.trans hj.symm)
  have hcut := hy.subtour S hSne hSproper
  have hcost := hvalue (delta S) (delta_symm S)
  rw [objective_delta hy.symm] at hcost
  have hsum : (∑ p, delta S p.1 (R p).1) =
      ((univ.filter fun p : V × Bool ↦ g p.1 ≠ g (R p).1).card : ℝ) := by
    rw [card_filter, Nat.cast_sum]
    apply sum_congr rfl
    intro p _
    cases hp : g p.1 <;> cases hq : g (R p).1 <;> simp [S, delta, hp, hq]
  rw [hsum] at hcost
  have hreal : (4 : ℝ) ≤
      ((univ.filter fun p : V × Bool ↦ g p.1 ≠ g (R p).1).card : ℝ) := by
    linarith
  exact_mod_cast hreal

theorem rotation_support {V : Type} [Fintype V] [DecidableEq V]
    {y : V → V → ℝ} (hy : SubtourFeasible y)
    (hhalf : ∀ i j, y i j = 0 ∨ y i j = 1 / 2)
    (z : V → Bool) (hz : ∀ i j, z i = z j → y i j = 0)
    (R : Equiv.Perm (V × Bool)) (hR : ∀ p, p.1 ≠ (R p).1)
    (hvalue : ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) →
      objective c y = (∑ p, c p.1 (R p).1) / 2) :
    (∀ g : V → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : V × Bool ↦ g p.1 ≠ g (R p).1).card) ∧
    Function.Injective (fun p ↦ s(p.1, (R p).1)) ∧
    ∀ p, z p.1 ≠ z (R p).1 := by
  have hedge (p : V × Bool) : y p.1 (R p).1 = 1 / 2 := by
    have heq := hvalue (edgeInd p.1 (R p).1) (edgeInd_symm _ _)
    rw [objective_edge_value hy.symm] at heq
    have hone : 1 ≤ ∑ q, edgeInd p.1 (R p).1 q.1 (R q).1 := by
      calc
        (1 : ℝ) = edgeInd p.1 (R p).1 p.1 (R p).1 := by simp [edgeInd, hR p]
        _ ≤ _ := single_le_sum
          (fun q _ ↦ edgeInd_nonneg p.1 (R p).1 q.1 (R q).1) (mem_univ p)
    rcases hhalf p.1 (R p).1 with h | h
    · rw [h] at heq
      linarith
    · exact h
  have edge_one (p q : V × Bool)
      (h : s(q.1, (R q).1) = s(p.1, (R p).1)) :
      edgeInd p.1 (R p).1 q.1 (R q).1 = 1 := by
    rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · simp [edgeInd, h₁, h₂, hR p]
    · simp [edgeInd, h₁, h₂, hR p]
  have hinj : Function.Injective (fun p : V × Bool ↦ s(p.1, (R p).1)) := by
    intro p q hpq
    by_contra hpne
    have heq := hvalue (edgeInd p.1 (R p).1) (edgeInd_symm _ _)
    rw [objective_edge_value hy.symm, hedge p] at heq
    have hp : edgeInd p.1 (R p).1 p.1 (R p).1 = 1 := edge_one p p rfl
    have hq : edgeInd p.1 (R p).1 q.1 (R q).1 = 1 := edge_one p q hpq.symm
    have htwo : (2 : ℝ) ≤ ∑ t, edgeInd p.1 (R p).1 t.1 (R t).1 := by
      calc
        (2 : ℝ) = ∑ t ∈ ({p, q} : Finset (V × Bool)),
            edgeInd p.1 (R p).1 t.1 (R t).1 := by norm_num [hpne, hp, hq]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun t _ _ ↦ edgeInd_nonneg p.1 (R p).1 t.1 (R t).1)
    linarith
  refine ⟨rotation_cut hy R hvalue, hinj, ?_⟩
  · intro p hsame
    have hyzero := hz p.1 (R p).1 hsame
    rw [hedge p] at hyzero
    norm_num at hyzero

#print axioms rotation_support

end
end RailBridge
