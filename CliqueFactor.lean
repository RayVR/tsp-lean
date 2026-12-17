import CliqueMoments
import TensorVariance
import MatchingMatrices

/-!
# Clique moment factorization

The function `mask` removes terms with edges that are not permitted.
The quadratic form of the remaining terms uses one matrix for each clique.
-/

namespace CliqueFactor

open Finset CliqueMoments TensorVariance MatchingMatrices

noncomputable section

private theorem localPairs_union {W I : Type} [DecidableEq W] [DecidableEq I]
    (A B : Finset ((W × I) × (W × I))) (w : W) :
    localPairs (A ∪ B) w = localPairs A w ∪ localPairs B w := by
  simp [localPairs, filter_union, image_union]

/-- The matching matrix of clique `w`. -/
def family {W I T : Type} [DecidableEq W] [DecidableEq I]
    (k : ℕ) (S : T → Finset ((W × I) × (W × I))) (w : W) : Matrix T T ℝ :=
  K k (fun i => localPairs (S i) w)

/-- The coefficient `y i` if all edges in `S i` are valid, or zero if not. -/
def mask {W I T : Type} [DecidableEq W] [DecidableEq I]
    (σ : (W × I) → (W × I)) (S : T → Finset ((W × I) × (W × I))) (y : T → ℝ) (i : T) : ℝ :=
  if ∀ e ∈ S i, e.2 = σ e.1 ∨ e.1.1 = e.2.1 then y i else 0

/-- The moment quadratic form equals `quad (family k S) (mask σ S y)`. -/
theorem quad_eq {W I T : Type} [Fintype W] [DecidableEq W] [DecidableEq I] [Fintype T]
    (k : ℕ) (σ : (W × I) → (W × I))
    (S : T → Finset ((W × I) × (W × I))) (y : T → ℝ) :
    (∑ i : T, ∑ j : T, y i * y j * moment k σ (S i ∪ S j)) =
      quad (family k S) (mask σ S y) := by
  unfold quad
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hi : ∀ e ∈ S i, e.2 = σ e.1 ∨ e.1.1 = e.2.1
  · by_cases hj : ∀ e ∈ S j, e.2 = σ e.1 ∨ e.1.1 = e.2.1
    · have hij : ∀ e ∈ S i ∪ S j, e.2 = σ e.1 ∨ e.1.1 = e.2.1 := by
        intro e he
        rcases mem_union.mp he with he | he
        · exact hi e he
        · exact hj e he
      simp only [moment, if_pos hij, mask, if_pos hi, if_pos hj, family, K, Matrix.of_apply,
        localPairs_union]
    · have hij : ¬ ∀ e ∈ S i ∪ S j, e.2 = σ e.1 ∨ e.1.1 = e.2.1 :=
        fun h => hj fun e he => h e (mem_union_right _ he)
      simp [moment, if_neg hij, mask, if_neg hj]
  · have hij : ¬ ∀ e ∈ S i ∪ S j, e.2 = σ e.1 ∨ e.1.1 = e.2.1 :=
      fun h => hi fun e he => h e (mem_union_left _ he)
    simp [moment, if_neg hij, mask, if_neg hi]

/-- One added edge divides the moment quadratic form into an involution term and a clique term. -/
theorem insert_eq {W I T : Type} [Fintype W] [DecidableEq W] [DecidableEq I] [Fintype T]
    (k : ℕ) (σ : (W × I) → (W × I)) (separate : ∀ u : W × I, (σ u).1 ≠ u.1)
    (S : T → Finset ((W × I) × (W × I))) (y : T → ℝ) (u v : W × I) :
    (∑ i : T, ∑ j : T, y i * y j * moment k σ (insert (u, v) (S i ∪ S j))) =
      (if σ u = v then quad (family k S) (mask σ S y) else 0) +
      (if u.1 = v.1 then
        localQuad (family k S) (mask σ S y) u.1 (E k (fun i => localPairs (S i) u.1) u.2 v.2)
      else 0) := by
  by_cases hσ : σ u = v
  · have hcl : u.1 ≠ v.1 := fun h => separate u (by rw [hσ, h])
    rw [if_pos hσ, if_neg hcl, add_zero, ← quad_eq k σ S y]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [← hσ, moment_insert_involution k separate (S i ∪ S j) u]
  · by_cases hcl : u.1 = v.1
    · rw [if_neg hσ, if_pos hcl, zero_add]
      unfold localQuad
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      by_cases hi : ∀ e ∈ S i, e.2 = σ e.1 ∨ e.1.1 = e.2.1
      · by_cases hj : ∀ e ∈ S j, e.2 = σ e.1 ∨ e.1.1 = e.2.1
        · have hins : ∀ e ∈ insert (u, v) (S i ∪ S j), e.2 = σ e.1 ∨ e.1.1 = e.2.1 := by
            intro e he
            rcases mem_insert.mp he with rfl | he
            · exact Or.inr hcl
            · rcases mem_union.mp he with he | he
              · exact hi e he
              · exact hj e he
          rw [moment, if_pos hins, mask, if_pos hi, mask, if_pos hj]
          rw [← mul_prod_erase univ
            (fun w => OddConditioning.tightMoment k (localPairs (insert (u, v) (S i ∪ S j)) w))
            (mem_univ u.1)]
          have hloc :
              localPairs (insert (u, v) (S i ∪ S j)) u.1 =
                insert (u.2, v.2) (localPairs (S i) u.1 ∪ localPairs (S j) u.1) := by
            rw [localPairs_insert_eq (S i ∪ S j) rfl hcl.symm, localPairs_union]
          have herase :
              ∏ w ∈ univ.erase u.1,
                OddConditioning.tightMoment k (localPairs (insert (u, v) (S i ∪ S j)) w) =
                ∏ w ∈ univ.erase u.1, family k S w i j := by
            refine prod_congr rfl fun w hw => ?_
            have hwu : u.1 ≠ w := (mem_erase.mp hw).1.symm
            rw [localPairs_insert_of_ne (S i ∪ S j) (fun h => hwu h.1), localPairs_union]
            rfl
          rw [hloc, herase]
          rfl
        · have hins : ¬ ∀ e ∈ insert (u, v) (S i ∪ S j), e.2 = σ e.1 ∨ e.1.1 = e.2.1 :=
            fun h => hj fun e he => h e (mem_insert_of_mem (mem_union_right _ he))
          simp [moment, if_neg hins, mask, if_neg hj]
      · have hins : ¬ ∀ e ∈ insert (u, v) (S i ∪ S j), e.2 = σ e.1 ∨ e.1.1 = e.2.1 :=
          fun h => hi fun e he => h e (mem_insert_of_mem (mem_union_left _ he))
        simp [moment, if_neg hins, mask, if_neg hi]
    · rw [if_neg hσ, if_neg hcl, add_zero]
      refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
      rw [moment_insert_forbidden k separate (S i ∪ S j) hσ hcl, mul_zero]

/-- Each set `S i` has a clique support of size not more than `(S i).card`. -/
theorem support {W I T : Type} [DecidableEq W] [DecidableEq I]
    (S : T → Finset ((W × I) × (W × I))) :
    ∃ s : T → Finset W,
      (∀ i, (s i).card ≤ (S i).card) ∧
      (∀ i w, w ∉ s i → localPairs (S i) w = ∅) := by
  refine ⟨fun i => (S i).image (fun e => e.1.1), fun i => card_image_le, fun i w hw => ?_⟩
  simp only [localPairs, image_eq_empty, filter_eq_empty_iff]
  intro e he h
  exact hw (mem_image.mpr ⟨e, he, h.1⟩)

#print axioms quad_eq
#print axioms insert_eq
#print axioms support

end

end CliqueFactor
