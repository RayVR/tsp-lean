import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.AlgebraMap
import NullMoments

namespace MatchingFactorial

open Finset

noncomputable section

variable {E : Type*} [DecidableEq E]

/-- The edge-count operator inserts one edge from `F`. -/
def countOp (F : Finset E) : Module.End ℝ (Finset E → ℝ) where
  toFun m A := ∑ e ∈ F, m (insert e A)
  map_add' m n := by
    funext A
    simp only [Pi.add_apply,sum_add_distrib]
  map_smul' c m := by
    funext A
    simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]

/-- The moment of a univariate polynomial in the edge count. -/
def polyMoment (F : Finset E) (p : Polynomial ℝ)
    (m : Finset E → ℝ) (A : Finset E) : ℝ :=
  ((Polynomial.aeval (countOp F) p) m) A

/-- The first count moment is the sum of singleton edge moments. -/
def expectedCount (F : Finset E) (m : Finset E → ℝ) : ℝ :=
  ∑ e ∈ F, m {e}

theorem polyMoment_X (F : Finset E) (m : Finset E → ℝ) :
    polyMoment F Polynomial.X m ∅ = expectedCount F m := by
  simp [polyMoment,expectedCount,countOp]

private theorem desc_abs_le_of_moments (F : Finset E) :
    ∀ j : ℕ, ∀ m : Finset E → ℝ, ∀ A : Finset E, ∀ ε : ℝ, 0 ≤ ε →
      (∀ B ∈ F.powersetCard j, |m (A ∪ B)| ≤ ε) →
      |polyMoment F (descPochhammer ℝ j) m A| ≤ (F.card : ℝ)^j * ε := by
  intro j
  induction j with
  | zero =>
      intro m A ε _ hbound
      have h := hbound ∅ (by simp)
      simpa [polyMoment] using h
  | succ j ih =>
      intro m A ε hε hbound
      let n : Finset E → ℝ := fun C => countOp F m C - (j : ℝ) * m C
      have hn : ∀ B ∈ F.powersetCard j,
          |n (A ∪ B)| ≤ (F.card : ℝ) * ε := by
        intro B hB
        have hBF : B ⊆ F := (mem_powersetCard.mp hB).1
        have hBj : B.card = j := (mem_powersetCard.mp hB).2
        have hin : ∑ e ∈ B, m (insert e (A ∪ B)) = (j : ℝ) * m (A ∪ B) := by
          calc
            _ = ∑ _e ∈ B, m (A ∪ B) := sum_congr rfl fun e he => by
              rw [insert_eq_of_mem]
              exact mem_union_right A he
            _ = (j : ℝ) * m (A ∪ B) := by simp [hBj]
        have hout :
            |∑ e ∈ F \ B, m (insert e (A ∪ B))| ≤
              ((F \ B).card : ℝ) * ε := by
          calc
            _ ≤ ∑ e ∈ F \ B, |m (insert e (A ∪ B))| :=
              Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _e ∈ F \ B, ε := sum_le_sum fun e he => by
              have heF : e ∈ F := (mem_sdiff.mp he).1
              have heB : e ∉ B := (mem_sdiff.mp he).2
              have hC : insert e B ∈ F.powersetCard (j + 1) := by
                rw [mem_powersetCard]
                exact ⟨insert_subset heF hBF,by rw [card_insert_of_not_mem heB,hBj]⟩
              have hb := hbound (insert e B) hC
              rw [show insert e (A ∪ B) = A ∪ insert e B by ext x; simp [or_assoc]]
              exact hb
            _ = ((F \ B).card : ℝ) * ε := by simp
        have hn_eq : n (A ∪ B) = ∑ e ∈ F \ B, m (insert e (A ∪ B)) := by
          have hsplit := sum_sdiff hBF (f := fun e => m (insert e (A ∪ B)))
          change (∑ e ∈ F, m (insert e (A ∪ B))) - (j : ℝ) * m (A ∪ B) = _
          rw [← hsplit,hin]
          ring
        rw [hn_eq]
        have hcard : (F \ B).card ≤ F.card := card_le_card sdiff_subset
        exact hout.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hε)
      have hmain := ih n A ((F.card : ℝ) * ε)
        (mul_nonneg (Nat.cast_nonneg _) hε) hn
      rw [polyMoment,descPochhammer_succ_right,map_mul]
      have heval :
          (Polynomial.aeval (countOp F) (Polynomial.X - (j : Polynomial ℝ))) m = n := by
        funext C
        simp [n,countOp]
      change |((Polynomial.aeval (countOp F) (descPochhammer ℝ j))
        ((Polynomial.aeval (countOp F) (Polynomial.X - (j : Polynomial ℝ))) m)) A| ≤ _
      rw [heval]
      change |polyMoment F (descPochhammer ℝ j) n A| ≤ _
      calc
        _ ≤ (F.card : ℝ)^j * ((F.card : ℝ) * ε) := hmain
        _ = (F.card : ℝ)^(j+1) * ε := by rw [pow_succ]; ring

/-- Approximate matching-size zeros bound the falling-factorial expectation. -/
theorem desc_expectation_abs_le (F : Finset E) (j : ℕ) (m : Finset E → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hbound : ∀ B ∈ F.powersetCard j, |m B| ≤ ε) :
    |polyMoment F (descPochhammer ℝ j) m ∅| ≤ (F.card : ℝ)^j * ε := by
  apply desc_abs_le_of_moments F j m ∅ ε hε
  simpa using hbound

/-- The factorial moment is zero if each subset of the selected size has zero moment. -/
theorem desc_expectation_zero (F : Finset E) (j : ℕ) (m : Finset E → ℝ)
    (hzero : ∀ B ∈ F.powersetCard j, m B = 0) :
    polyMoment F (descPochhammer ℝ j) m ∅ = 0 := by
  have h := desc_expectation_abs_le F j m (ε := 0) le_rfl (by
    intro B hB
    simp [hzero B hB])
  exact abs_eq_zero.mp (le_antisymm (by simpa using h) (abs_nonneg _))

/-- One more count factor costs one more power of the family size. -/
theorem X_mul_desc_expectation_abs_le (F : Finset E) (j : ℕ)
    (m : Finset E → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hbound : ∀ e ∈ F, ∀ B ∈ F.powersetCard j, |m (insert e B)| ≤ ε) :
    |polyMoment F (Polynomial.X * descPochhammer ℝ j) m ∅| ≤
      (F.card : ℝ)^(j+1) * ε := by
  simp only [polyMoment,map_mul,Polynomial.aeval_X]
  change |∑ e ∈ F, polyMoment F (descPochhammer ℝ j) m {e}| ≤ _
  calc
    _ ≤ ∑ e ∈ F, |polyMoment F (descPochhammer ℝ j) m {e}| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e ∈ F, (F.card : ℝ)^j * ε := sum_le_sum fun e he => by
      apply desc_abs_le_of_moments F j m {e} ε hε
      intro B hB
      rw [show {e} ∪ B = insert e B by ext x; simp [or_comm]]
      exact hbound e he B hB
    _ = (F.card : ℝ)^(j+1) * ε := by
      simp [pow_succ]
      ring

/-- One more degree of zeros gives zero expectation for the product with `X`. -/
theorem X_mul_desc_expectation_zero (F : Finset E) (j : ℕ) (m : Finset E → ℝ)
    (hzero : ∀ e ∈ F, ∀ B ∈ F.powersetCard j, m (insert e B) = 0) :
    polyMoment F (Polynomial.X * descPochhammer ℝ j) m ∅ = 0 := by
  have h := X_mul_desc_expectation_abs_le F j m (ε := 0) le_rfl (by
    intro e he B hB
    simp [hzero e he B hB])
  exact abs_eq_zero.mp (le_antisymm (by simpa using h) (abs_nonneg _))

/-- A conflicting pair with zero moment gives a zero factorial moment. -/
theorem desc_expectation_zero_of_conflicts (F : Finset E) {j t : ℕ}
    (m : Finset E → ℝ) (hpsd : Localizing.PSD t m) (ht : 2 ≤ t)
    (hdegree : j ≤ 2*t)
    (hconflict : ∀ B ∈ F.powersetCard j,
      ∃ e ∈ B, ∃ f ∈ B, e ≠ f ∧ m {e,f} = 0) :
    polyMoment F (descPochhammer ℝ j) m ∅ = 0 := by
  apply desc_expectation_zero F j m
  intro B hB
  obtain ⟨e,he,f,hf,hef,hzero⟩ := hconflict B hB
  apply hpsd.zero_superset
  · rw [card_pair hef]
    exact ht
  · exact hzero
  · intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact he
    · exact hf
  · rw [(mem_powersetCard.mp hB).2]
    exact hdegree

/-- With one more degree, the same conclusion holds for the product with `X`. -/
theorem X_mul_desc_expectation_zero_of_conflicts (F : Finset E) {j t : ℕ}
    (m : Finset E → ℝ) (hpsd : Localizing.PSD t m) (ht : 2 ≤ t)
    (hdegree : j+1 ≤ 2*t)
    (hconflict : ∀ B ∈ F.powersetCard j,
      ∃ e ∈ B, ∃ f ∈ B, e ≠ f ∧ m {e,f} = 0) :
    polyMoment F (Polynomial.X * descPochhammer ℝ j) m ∅ = 0 := by
  apply X_mul_desc_expectation_zero F j m
  intro a ha B hB
  obtain ⟨e,he,f,hf,hef,hzero⟩ := hconflict B hB
  apply hpsd.zero_superset
  · rw [card_pair hef]
    exact ht
  · exact hzero
  · intro x hx
    apply mem_insert_of_mem
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact he
    · exact hf
  · exact (card_insert_le a B).trans (by
      rw [(mem_powersetCard.mp hB).2]
      exact hdegree)

#print axioms desc_expectation_zero
#print axioms X_mul_desc_expectation_zero
#print axioms desc_expectation_abs_le
#print axioms X_mul_desc_expectation_abs_le
#print axioms desc_expectation_zero_of_conflicts
#print axioms X_mul_desc_expectation_zero_of_conflicts

end

end MatchingFactorial
