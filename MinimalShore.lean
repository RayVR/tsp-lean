import TightExtreme
import TriangleMeasure

/-!
# Minimal tight shores

A smallest nontrivial tight shore has strict internal sparsity.
-/

namespace FractionalCuts

open Finset Set
open HalfCuts

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {U : V → V → V → ℝ}

/-- A tight shore of minimum size subject to the two cardinality conditions. -/
def IsMinimalTightShore (U : V → V → V → ℝ) (S : Finset V) : Prop :=
  3 ≤ S.card ∧ 2 ≤ Sᶜ.card ∧
    tripleMass U S = 2 * ((S.card : ℝ) - 2) ∧
    ∀ T : Finset V, 3 ≤ T.card → 2 ≤ Tᶜ.card →
      tripleMass U T = 2 * ((T.card : ℝ) - 2) → S.card ≤ T.card

/-- An extreme triple tensor has a smallest nontrivial tight shore. -/
theorem exists_minimal_tight_shore
    (hn : 5 ≤ Fintype.card V)
    (hU : U ∈ Set.extremePoints ℝ {W | TripleWeights W}) :
    ∃ S : Finset V, IsMinimalTightShore U S := by
  let P : ℕ → Prop := fun n => ∃ S : Finset V,
    S.card = n ∧ 3 ≤ S.card ∧ 2 ≤ Sᶜ.card ∧
      tripleMass U S = 2 * ((S.card : ℝ) - 2)
  obtain ⟨S₀, hS₀⟩ := extreme_tripleWeights_has_tight_cut hn hU
  have hP : ∃ n, P n := ⟨S₀.card, S₀, rfl, hS₀⟩
  let n := Nat.find hP
  obtain ⟨S, hcard, hthree, hcomp, htight⟩ := Nat.find_spec hP
  refine ⟨S, hthree, hcomp, htight, ?_⟩
  intro T hTthree hTcomp hTtight
  have hPT : P T.card := ⟨T, rfl, hTthree, hTcomp, hTtight⟩
  simpa [n, hcard] using Nat.find_min' hP hPT

private theorem complement_card_mono {A B : Finset V} (hAB : A ⊆ B) :
    Bᶜ.card ≤ Aᶜ.card := by
  rw [card_compl, card_compl]
  exact Nat.sub_le_sub_left (card_le_card hAB) _

private theorem strict_internal_slack
    (hu : TripleWeights U) {S T : Finset V}
    (hS : IsMinimalTightShore U S) (hTS : T ⊂ S) (hT : 3 ≤ T.card) :
    tripleMass U T < 2 * ((T.card : ℝ) - 2) := by
  have hproper : T ≠ univ := by
    intro h
    rw [h] at hTS
    exact (not_ssubset_of_subset (subset_univ S)) hTS
  have hle := hu.sparse T (by omega) hproper
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hcomp : 2 ≤ Tᶜ.card :=
    le_trans hS.2.1 (complement_card_mono hTS.1)
  have hmin := hS.2.2.2 T hT hcomp heq
  have hlt := card_lt_card hTS
  omega

/-- A smallest tight shore is a unit triple or has strict slack in each large proper subset. -/
theorem minimal_tight_shore_dichotomy
    (hu : TripleWeights U) {S : Finset V} (hS : IsMinimalTightShore U S) :
    (S.card = 3 ∧ tripleMass U S / 2 = 1) ∨
      (4 ≤ S.card ∧ ∀ T : Finset V, T ⊂ S → 3 ≤ T.card →
        tripleMass U T / 2 < (T.card : ℝ) - 2) := by
  by_cases hthree : S.card = 3
  · left
    refine ⟨hthree, ?_⟩
    rw [hS.2.2.1, hthree]
    norm_num
  · right
    have hthreele := hS.1
    refine ⟨by omega, ?_⟩
    intro T hTS hT
    have h := strict_internal_slack hu hS hTS hT
    linarith

/-- Each vertex of a nontriple minimal shore has internal lambda degree above one. -/
theorem minimal_tight_shore_internal_degree
    (hu : TripleWeights U) {S : Finset V} (hS : IsMinimalTightShore U S)
    (hcard : 4 ≤ S.card) {v : V} (hv : v ∈ S) :
    1 < (3 / 2 : ℝ) * ∑ a ∈ S, ∑ b ∈ S, U v a b := by
  have herasecard : (S.erase v).card = S.card - 1 := card_erase_of_mem hv
  have hsub : S.erase v ⊂ S := erase_ssubset hv
  have hthree : 3 ≤ (S.erase v).card := by omega
  have hslack := strict_internal_slack hu hS hsub hthree
  have hsplit := tripleMass_erase hu.arms hu.centers hu.diag S hv
  rw [hS.2.2.1] at hsplit
  rw [herasecard, Nat.cast_sub (by omega)] at hslack
  norm_num at hslack hsplit ⊢
  linarith

/-- The crossing mass of each internal split of a minimal tight shore has lower bound two. -/
theorem minimal_tight_shore_split
    (hu : TripleWeights U) {S A : Finset V} (hS : IsMinimalTightShore U S)
    (hA : A ⊆ S) (ha : 2 ≤ A.card) (hb : 2 ≤ (S \ A).card) :
    2 ≤ tripleMass U S / 2 - tripleMass U A / 2 - tripleMass U (S \ A) / 2 ∧
      (4 < S.card →
        2 < tripleMass U S / 2 - tripleMass U A / 2 - tripleMass U (S \ A) / 2) := by
  have hSproper : S ≠ (univ : Finset V) := by
    intro h
    have hc := hS.2.1
    rw [h] at hc
    simp at hc
  have hAproper : A ≠ (univ : Finset V) := by
    intro h
    apply hSproper
    apply Finset.univ_subset_iff.mp
    simpa [h] using hA
  have hBproper : S \ A ≠ (univ : Finset V) := by
    intro h
    apply hSproper
    apply Finset.univ_subset_iff.mp
    intro v _
    exact (mem_sdiff.mp (by simp [h] : v ∈ S \ A)).1
  have hAle := hu.sparse A ha hAproper
  have hBle := hu.sparse (S \ A) hb hBproper
  have hcardle := card_le_card hA
  have hcards : (S \ A).card + A.card = S.card := by
    rw [card_sdiff hA]
    omega
  have hcardsR : ((S \ A).card : ℝ) + A.card = S.card := by
    exact_mod_cast hcards
  constructor
  · rw [hS.2.2.1]
    linarith
  · intro hfour
    have hlarge : 3 ≤ A.card ∨ 3 ≤ (S \ A).card := by omega
    rcases hlarge with hAlarge | hBlarge
    · have hAssub : A ⊂ S := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hA, ?_⟩
        intro heq
        rw [heq] at hb
        simp at hb
      have hAlt := strict_internal_slack hu hS hAssub hAlarge
      rw [hS.2.2.1]
      linarith
    · have hBsub : S \ A ⊂ S := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, ?_⟩
        intro heq
        have : A = ∅ := by
          apply Finset.eq_empty_iff_forall_not_mem.mpr
          intro v hv
          have hvS : v ∈ S := hA hv
          have hvB : v ∈ S \ A := by rw [heq]; exact hvS
          exact (mem_sdiff.mp hvB).2 hv
        rw [this] at ha
        simp at ha
      have hBlt := strict_internal_slack hu hS hBsub hBlarge
      rw [hS.2.2.1]
      linarith

/-- Each city on a larger minimal shore sends less than four thirds to the complement. -/
theorem minimal_tight_shore_projected_across_lt
    (hu : TripleWeights U) {S : Finset V} (hS : IsMinimalTightShore U S)
    (hcard : 4 ≤ S.card) {v : V} (hv : v ∈ S) :
    ∑ a ∈ Sᶜ, used U v a < 4 / 3 := by
  have hinter := minimal_tight_shore_internal_degree hu hS hcard hv
  have hinside : ∑ a ∈ S, ∑ b ∈ S, U v a b ≤ ∑ a ∈ S, used U v a := by
    apply sum_le_sum
    intro a ha
    unfold used
    exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun b _ _ => hu.nonneg v a b
  have hpartition : (∑ a ∈ S, used U v a) + ∑ a ∈ Sᶜ, used U v a = 2 := by
    rw [← sum_union (disjoint_compl_right : Disjoint S Sᶜ)]
    rw [union_compl]
    simpa using hu.degree v
  linarith

#print axioms exists_minimal_tight_shore
#print axioms minimal_tight_shore_dichotomy
#print axioms minimal_tight_shore_internal_degree
#print axioms minimal_tight_shore_split
#print axioms minimal_tight_shore_projected_across_lt

end

end FractionalCuts
