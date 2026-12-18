import CanonicalTrees
import ExactToughness

/-!
# A one-tough test for each denominator
-/

namespace HalfCuts
open Finset FractionalCuts CutObjectives
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ} {k : ℕ} {M : Multiset (Finset V)}

/-- A canonical violation attains the minimum rounding gap. -/
theorem minimum_gap_violation (hx : SubtourFeasible x) (hn : 3 ≤ Fintype.card V)
    (hk : 0 < k) (r : V) (hf : ¬ Denominator k x) :
    ∃ M : Multiset (Finset V),
      (∀ S ∈ M, S.Nonempty ∧ r ∉ S) ∧
      (∀ A ∈ M, ∀ B ∈ M, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) ∧
      (∀ a b, Even (lengthSum M a b)) ∧
      (∀ S, M.count S < 2 * k) ∧
      (∀ S, large S → M.count S < k) ∧
      objective (treePrice M k) x < ((M.card ⌈/⌉ k : ℕ) : ℝ) ∧
      (∀ L : Multiset (Finset V), (∀ S ∈ L, S.Nonempty ∧ S ≠ univ) →
        (∀ a b, Even (lengthSum L a b)) →
        objective (treePrice L k) x < ((L.card ⌈/⌉ k : ℕ) : ℝ) →
        k * (M.card ⌈/⌉ k) - M.card ≤ k * (L.card ⌈/⌉ k) - L.card) := by
  classical
  let P (g : ℕ) := ∃ L : Multiset (Finset V), (∀ S ∈ L, S.Nonempty ∧ S ≠ univ) ∧
    (∀ a b, Even (lengthSum L a b)) ∧
    objective (treePrice L k) x < ((L.card ⌈/⌉ k : ℕ) : ℝ) ∧
    k * (L.card ⌈/⌉ k) - L.card = g
  have hex : ∃ g, P g := by
    rw [denominator_iff_laminar hx hn hk r] at hf
    push_neg at hf
    obtain ⟨L,hm,_,he,hl⟩ := hf
    exact ⟨_,L,fun S hs => ⟨(hm S hs).1,fun h => (hm S hs).2 (h.symm ▸ mem_univ _)⟩,he,hl,rfl⟩
  obtain ⟨L,hl,he,hfL,hg⟩ := Nat.find_spec hex
  obtain ⟨M,hm,hc,heM,h1,h2,hbad,hgap⟩ :=
    canonical_violation hx hk r L hl he (not_le.mpr hfL)
  refine ⟨M,hm,hc,heM,h1,h2,lt_of_not_ge hbad,?_⟩
  intro K hK heK hfK
  rw [hgap,hg]
  exact Nat.find_min' hex ⟨K,hK,heK,hfK,rfl⟩

/-- The test can use only trees with a one-tough support on edges without a rounding error. -/
theorem denominator_iff_tough (hx : SubtourFeasible x) (hn : 3 ≤ Fintype.card V)
    (hk : 0 < k) (r : V) :
    Denominator k x ↔ ∀ M : Multiset (Finset V),
      (∀ S ∈ M, S.Nonempty ∧ r ∉ S) →
      (∀ A ∈ M, ∀ B ∈ M, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) →
      (∀ a b, Even (lengthSum M a b)) →
      (∀ S, M.count S < 2 * k) →
      (∀ S, large S → M.count S < k) →
      (∀ (J : Type) [Fintype J], 2 ≤ Fintype.card J → ∀ A : J → Finset V,
        (∀ i, (A i).Nonempty) →
        (∀ i j, i ≠ j → Disjoint (A i) (A j)) →
        (∀ i j, i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, k ∣ halfDist M a b → x a b = 0) →
        Fintype.card J + ∑ i, (A i).card ≤ Fintype.card V) →
      ((M.card ⌈/⌉ k : ℕ) : ℝ) ≤ objective (treePrice M k) x := by
  refine ⟨fun h M hm hc he _ _ _ =>
    (denominator_iff_laminar hx hn hk r).mp h M hm hc he,?_⟩
  intro h
  by_contra hf
  obtain ⟨M,hm,hc,he,h1,h2,hbad,hmin⟩ := minimum_gap_violation hx hn hk r hf
  apply (not_le.mpr hbad)
  apply h M hm hc he h1 h2
  intro J _ hJ A
  exact exact_support_bound hx hn hk (fun S hs =>
    ⟨(hm S hs).1,fun h => (hm S hs).2 (h.symm ▸ mem_univ _)⟩) he hbad hmin hJ A

#print axioms minimum_gap_violation
#print axioms denominator_iff_tough
end
end HalfCuts
