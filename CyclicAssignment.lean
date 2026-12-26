import PathLabels
import PermutationCost

/-!
# One cyclic label at each city

A common labeling turns the exclusion of short cycles into a local
price on each arc. At these prices a fractional assignment suffices.
-/

namespace RailBridge.Layers
open Finset FractionalCuts TSPRealTours PathMinimum
noncomputable section

open Matrix

variable {V : Type} {s : ℕ}

/-- Each step pays the full fee unless it advances one label.
The full fee also caps the charge on a step that advances. -/
def stepPrice {α : Type} [LinearOrder α] (c : V → V → α) (R : α)
    (h : V → ZMod s) (i j : V) : α :=
  if h j = h i + 1 then min (c i j) R else R

theorem stepPrice_le {α : Type} [LinearOrder α] (c : V → V → α) (R : α)
    (h : V → ZMod s) (i j : V) : stepPrice c R h i j ≤ R := by
  unfold stepPrice
  split
  · exact min_le_right _ _
  exact le_rfl

variable [Fintype V] [DecidableEq V] {c : V → V → ℝ} {R B : ℝ}

/-- The labels are common to all entries of the fractional assignment. -/
def CyclicAssignment (c : V → V → ℝ) (s : ℕ) (R B : ℝ) : Prop :=
  ∃ (h : V → ZMod s) (M : Matrix V V ℝ), M ∈ doublyStochastic ℝ V ∧
    ∑ i, ∑ j, M i j * stepPrice c R h i j ≤ B

theorem CyclicAssignment.of_perm (h : V → ZMod s) (σ : Equiv.Perm V)
    (hb : ∑ i, stepPrice c R h i (σ i) ≤ B) : CyclicAssignment c s R B :=
  ⟨h,σ.permMatrix ℝ,permMatrix_mem_doublyStochastic,(perm_cost _ _).trans_le hb⟩

/-- A fractional assignment with one set of labels loses no reward
when converted to a partial assignment without short cycles. -/
theorem CyclicAssignment.local_assignment (ha : CyclicAssignment c s R B) :
    LocalAssignment c s R B := by
  obtain ⟨h,M,hm,hb⟩ := ha
  obtain ⟨σ,hσ⟩ := perm_le_fractional (stepPrice c R h) hm
  let P := univ.filter fun i => stepPrice c R h i (σ i) < R
  have hp (i) (hi : i ∈ P) : h (σ i) = h i + 1 ∧ c i (σ i) < R := by
    obtain ⟨_,hi⟩ := mem_filter.mp hi
    unfold stepPrice at hi
    split at hi
    · exact ⟨by assumption, (min_lt_iff.mp hi).resolve_right (lt_irrefl _)⟩
    exact (lt_irrefl _ hi).elim
  refine ⟨P,σ,σ.injective.injOn,fun i hi => (hp i hi).2,?_,?_⟩
  · intro T ht hn hc
    exact Nat.le_of_dvd (card_pos.mpr hn)
      (cycle_multiple h σ.injective.injOn hc (fun i hi => (hp i (ht hi)).1))
  calc
    _ ≤ ∑ i, (R - stepPrice c R h i (σ i)) := by
      rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
      exact sub_le_sub_left (hσ.trans hb) _
    _ = _ := by
      unfold P
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : stepPrice c R h i (σ i) < R
      · have ⟨hh,he⟩ := hp i (mem_filter.mpr ⟨mem_univ _,hi⟩)
        rw [if_pos hi,stepPrice,if_pos hh,min_eq_left he.le]
      rw [if_neg hi,le_antisymm (stepPrice_le c R h i (σ i)) (not_lt.mp hi),sub_self]

/-- Open each cycle and assign labels along the resulting paths.
The modulus can differ from the minimum cycle length. -/
theorem LocalAssignment.cyclic {k : ℕ} (ha : LocalAssignment c k R B)
    (hc : ∀ i j, 0 ≤ c i j) {δ : ℝ} (hδ : 0 ≤ δ) (hR : R ≤ k * δ) (s : ℕ) :
    CyclicAssignment c s R (B + Fintype.card V * δ) := by
  classical
  obtain ⟨Q,f,hi,hfree,hb⟩ := ha.acyclic hc hδ hR
  obtain ⟨h,hh⟩ := path_increments (fun _ => (1 : ZMod s)) hfree
  let e := Equiv.Set.imageOfInjOn f (↑Q : Set V) hi
  let σ := e.extendSubtype
  have he (i) (hi : i ∈ Q) : σ i = f i := e.extendSubtype_apply_of_mem _ hi
  refine CyclicAssignment.of_perm h σ ?_
  have hsum : (∑ i ∈ Q, (R - c i (f i))) ≤ ∑ i, (R - stepPrice c R h i (σ i)) := calc
    _ ≤ ∑ i ∈ Q, (R - stepPrice c R h i (σ i)) := by
      apply sum_le_sum
      intro i hi
      rw [he i hi,stepPrice,if_pos (hh i hi)]
      exact sub_le_sub_left (min_le_left _ _) _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => sub_nonneg.mpr (stepPrice_le _ _ _ _ _))
  have hle := hb.trans hsum
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at hle
  linarith only [hle]

#print axioms LocalAssignment.cyclic
#print axioms CyclicAssignment.local_assignment

end
end RailBridge.Layers
