import Petersen

/-!
# A parity condition for matchings of the Petersen graph

A perfect matching uses one or five spokes.
If 3k matchings cover each edge k times, the number with five spokes is k/2.
-/

namespace Petersen

open Finset

noncomputable section

def outerEdge (i : Fin 5) : Fin 15 := ⟨i.val, by omega⟩

def spokeEdge (i : Fin 5) : Fin 15 := ⟨i.val + 5, by omega⟩

def innerEdge (i : Fin 5) : Fin 15 := ⟨i.val + 10, by omega⟩

def IsFactor (D : Finset (Fin 15)) : Prop :=
  (∀ i : Fin 5,
    (if outerEdge i ∈ D then 1 else 0) +
        (if outerEdge (i - 1) ∈ D then 1 else 0) +
        (if spokeEdge i ∈ D then 1 else 0) = 1) ∧
  ∀ i : Fin 5,
    (if innerEdge i ∈ D then 1 else 0) +
        (if innerEdge (i - 2) ∈ D then 1 else 0) +
        (if spokeEdge i ∈ D then 1 else 0) = 1

def spokeSet (D : Finset (Fin 15)) : Finset (Fin 5) :=
  univ.filter fun i ↦ spokeEdge i ∈ D

private def outerSet (D : Finset (Fin 15)) : Finset (Fin 5) :=
  univ.filter fun i ↦ outerEdge i ∈ D

private def innerSet (D : Finset (Fin 15)) : Finset (Fin 5) :=
  univ.filter fun i ↦ innerEdge i ∈ D

private theorem compatible_spoke_count :
    ∀ S : Finset (Fin 5),
      (∃ O : Finset (Fin 5), ∀ i : Fin 5,
        (if i ∈ O then 1 else 0) +
            (if i - 1 ∈ O then 1 else 0) +
            (if i ∈ S then 1 else 0) = 1) →
      (∃ H : Finset (Fin 5), ∀ i : Fin 5,
        (if i ∈ H then 1 else 0) +
            (if i - 2 ∈ H then 1 else 0) +
            (if i ∈ S then 1 else 0) = 1) →
      S.card = 1 ∨ S.card = 5 := by
  decide

theorem factor_spoke_count {D : Finset (Fin 15)} (hD : IsFactor D) :
    (spokeSet D).card = 1 ∨ (spokeSet D).card = 5 := by
  apply compatible_spoke_count (spokeSet D)
  · refine ⟨outerSet D, ?_⟩
    intro i
    simpa [outerSet, spokeSet] using hD.1 i
  · refine ⟨innerSet D, ?_⟩
    intro i
    simpa [innerSet, spokeSet] using hD.2 i

def allSpokes : Finset (Fin 15) :=
  {spokeEdge 0, spokeEdge 1, spokeEdge 2, spokeEdge 3, spokeEdge 4}

def singleSpokeFactor (i : Fin 5) : Finset (Fin 15) :=
  {spokeEdge i, outerEdge (i + 1), outerEdge (i + 3),
    innerEdge (i + 1), innerEdge (i + 2)}

theorem allSpokes_isFactor : IsFactor allSpokes := by
  constructor
  · intro i
    fin_cases i <;> decide
  · intro i
    fin_cases i <;> decide

theorem singleSpokeFactor_isFactor (i : Fin 5) : IsFactor (singleSpokeFactor i) := by
  fin_cases i <;> constructor <;> intro j <;> fin_cases j <;> decide

theorem even_cover {K : Type} [Fintype K] (k : ℕ)
    (hk : Fintype.card K = 3 * k) (D : K → Finset (Fin 15))
    (hD : ∀ i, IsFactor (D i))
    (he : ∀ e, (univ.filter fun i ↦ e ∈ D i).card = k) : Even k := by
  classical
  let A : Finset K := univ.filter fun i ↦ (spokeSet (D i)).card = 5
  have hdouble : ∑ i, (spokeSet (D i)).card = 5 * k := by
    simp only [spokeSet, card_filter]
    rw [sum_comm]
    simp only [← card_filter, he, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hcount (i : K) :
      (spokeSet (D i)).card = 1 + 4 * (if i ∈ A then 1 else 0) := by
    rcases factor_spoke_count (hD i) with h | h <;> simp [A, h]
  simp only [hcount, sum_add_distrib, ← mul_sum, ← card_filter, sum_const,
    smul_eq_mul, card_univ, hk, mul_one, filter_mem_eq_inter, univ_inter] at hdouble
  refine ⟨A.card, ?_⟩
  omega

def sixFactors (j : Fin 6) : Finset (Fin 15) :=
  match j.val with
  | 0 => allSpokes
  | 1 => singleSpokeFactor 0
  | 2 => singleSpokeFactor 1
  | 3 => singleSpokeFactor 2
  | 4 => singleSpokeFactor 3
  | _ => singleSpokeFactor 4

theorem exists_six_factors :
    ∃ D : Fin 6 → Finset (Fin 15),
      (∀ j, IsFactor (D j)) ∧
        ∀ e, (univ.filter fun j ↦ e ∈ D j).card = 2 := by
  refine ⟨sixFactors, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact allSpokes_isFactor
    all_goals exact singleSpokeFactor_isFactor _
  · intro e
    fin_cases e <;> decide

#print axioms even_cover
#print axioms exists_six_factors

end
end Petersen
