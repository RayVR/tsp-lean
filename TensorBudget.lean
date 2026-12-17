import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Hadamard
import Mathlib.Data.Real.StarOrdered
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
This module proves the budget bound for Hadamard products of real `PosSemidef` matrices.
-/

namespace TensorBudget

open Finset Matrix

noncomputable section

/-- A real `PosSemidef` matrix gives a nonnegative quadratic form. -/
theorem quadratic_nonneg {T : Type*} [Fintype T] {M : Matrix T T ℝ}
    (hM : M.PosSemidef) (a : T → ℝ) :
    0 ≤ ∑ i : T, ∑ j : T, a i * a j * M i j := by
  have h := hM.2 a
  have hEq : dotProduct (star a) (M *ᵥ a) = ∑ i : T, ∑ j : T, a i * a j * M i j := by
    simp only [dotProduct, mulVec, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rwa [hEq] at h

/-- The Hadamard product of two real `PosSemidef` matrices is `PosSemidef`. -/
theorem posSemidef_hadamard {T : Type*} [Fintype T] {A B : Matrix T T ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A.hadamard B).PosSemidef := by
  obtain ⟨U, rfl⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp hA
  obtain ⟨V, rfl⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp hB
  let P : Matrix (T × T) T ℝ := Matrix.of fun pq i => U pq.1 i * V pq.2 i
  have hEq : (Uᴴ * U).hadamard (Vᴴ * V) = Pᴴ * P := by
    ext i j
    simp only [hadamard_apply, mul_apply, conjTranspose_apply, star_trivial, P, of_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  rw [hEq]
  exact Matrix.posSemidef_conjTranspose_mul_self P

private theorem posSemidef_allOnes {T : Type*} [Fintype T] :
    Matrix.PosSemidef (Matrix.of fun _ _ : T => (1 : ℝ)) := by
  let E : Matrix Unit T ℝ := Matrix.of fun _ _ => (1 : ℝ)
  have hEq : (Matrix.of fun _ _ : T => (1 : ℝ)) = Eᴴ * E := by
    ext i j
    simp [E, mul_apply]
  rw [hEq]
  exact Matrix.posSemidef_conjTranspose_mul_self E

/-- The Hadamard product of real `PosSemidef` matrices on a finite set is `PosSemidef`. -/
theorem posSemidef_entrywiseProd {T W : Type*} [Fintype T]
    (S : Finset W) (M : W → Matrix T T ℝ)
    (hM : ∀ w ∈ S, (M w).PosSemidef) :
    Matrix.PosSemidef (Matrix.of fun i j : T => ∏ w ∈ S, M w i j) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using (posSemidef_allOnes (T := T))
  | @insert w S hw ih =>
    have hEq :
        (Matrix.of fun i j : T => ∏ v ∈ insert w S, M v i j) =
          (M w).hadamard (Matrix.of fun i j : T => ∏ v ∈ S, M v i j) := by
      ext i j
      simp [Finset.prod_insert hw]
    rw [hEq]
    exact posSemidef_hadamard
      (hM w (Finset.mem_insert_self w S))
      (ih fun v hv => hM v (Finset.mem_insert_of_mem hv))

private def factorTerm {T W : Type*} [Fintype W] [DecidableEq W]
    (K C : W → Matrix T T ℝ) (A : Finset W) : Matrix T T ℝ :=
  Matrix.of fun i j =>
    (∏ v ∈ A, C v i j) * ∏ v ∈ Finset.univ \ A, (K v - C v) i j

private theorem factorTerm_posSemidef {T W : Type*} [Fintype T] [Fintype W] [DecidableEq W]
    {K C : W → Matrix T T ℝ}
    (hKC : ∀ w, (K w - C w).PosSemidef)
    (hC : ∀ w, (C w).PosSemidef)
    (A : Finset W) :
    (factorTerm K C A).PosSemidef := by
  have hEq :
      factorTerm K C A =
        (Matrix.of fun i j => ∏ v ∈ A, C v i j).hadamard
          (Matrix.of fun i j => ∏ v ∈ Finset.univ \ A, (K v - C v) i j) := by
    ext i j
    rfl
  rw [hEq]
  exact posSemidef_hadamard
    (posSemidef_entrywiseProd A C fun w _ => hC w)
    (posSemidef_entrywiseProd (Finset.univ \ A) (fun w => K w - C w) fun w _ => hKC w)

private theorem factorTerm_eq_zero_of_lt_card {T W : Type*} [Fintype W] [DecidableEq W]
    {d : ℕ} {K C : W → Matrix T T ℝ}
    {s : T → Finset W}
    (hs : ∀ i, (s i).card ≤ d)
    (hsupp : ∀ i w, w ∉ s i → ∀ j, C w i j = 0)
    {A : Finset W} (hA : d < A.card) (i j : T) :
    factorTerm K C A i j = 0 := by
  have hNotSub : ¬ A ⊆ s i := by
    intro hSub
    have hCard : A.card ≤ (s i).card := Finset.card_le_card hSub
    have hLe : A.card ≤ d := hCard.trans (hs i)
    exact (not_le_of_gt hA) hLe
  obtain ⟨w, hwA, hwNotS⟩ := Finset.not_subset.mp hNotSub
  have hProdZero : (∏ v ∈ A, C v i j) = 0 :=
    Finset.prod_eq_zero hwA (hsupp i w hwNotS j)
  simp [factorTerm, hProdZero]

private theorem full_prod_expand {T W : Type*} [Fintype W] [DecidableEq W]
    (K C : W → Matrix T T ℝ) (i j : T) :
    (∏ v : W, K v i j) = ∑ A : Finset W, factorTerm K C A i j := by
  have hSplit : ∀ v : W, K v i j = C v i j + (K v - C v) i j := by
    intro v
    simp [Matrix.sub_apply]
  calc
    (∏ v : W, K v i j) = ∏ v ∈ (Finset.univ : Finset W), (C v i j + (K v - C v) i j) := by
      refine Finset.prod_congr rfl fun v _ => hSplit v
    _ = ∑ A ∈ (Finset.univ : Finset W).powerset,
          (∏ v ∈ A, C v i j) * ∏ v ∈ Finset.univ \ A, (K v - C v) i j :=
      Finset.prod_add (fun v => C v i j) (fun v => (K v - C v) i j) Finset.univ
    _ = ∑ A : Finset W, factorTerm K C A i j := by
      simp [factorTerm]

private theorem forced_prod_expand {T W : Type*} [Fintype W] [DecidableEq W]
    (K C : W → Matrix T T ℝ) (w : W) (i j : T) :
    C w i j * ∏ v ∈ Finset.univ.erase w, K v i j =
      ∑ A ∈ (Finset.univ : Finset (Finset W)).filter (fun A => w ∈ A),
        factorTerm K C A i j := by
  have hSplit : ∀ v : W, K v i j = C v i j + (K v - C v) i j := by
    intro v
    simp [Matrix.sub_apply]
  calc
    C w i j * ∏ v ∈ Finset.univ.erase w, K v i j
        = C w i j * ∏ v ∈ Finset.univ.erase w, (C v i j + (K v - C v) i j) := by
          congr 1
          refine Finset.prod_congr rfl fun v _ => hSplit v
    _ = C w i j * ∑ B ∈ (Finset.univ.erase w).powerset,
          (∏ v ∈ B, C v i j) * ∏ v ∈ (Finset.univ.erase w) \ B, (K v - C v) i j := by
          rw [Finset.prod_add]
    _ = ∑ B ∈ (Finset.univ.erase w).powerset,
          C w i j * ((∏ v ∈ B, C v i j) * ∏ v ∈ (Finset.univ.erase w) \ B, (K v - C v) i j) := by
          rw [Finset.mul_sum]
    _ = ∑ A ∈ (Finset.univ : Finset (Finset W)).filter (fun A => w ∈ A),
          factorTerm K C A i j := by
          refine Finset.sum_bij (fun B _ => insert w B) ?_ ?_ ?_ ?_
          · intro B _
            simp
          · intro B₁ hB₁ B₂ hB₂ hEq
            have hw₁ : w ∉ B₁ := fun hw =>
              (Finset.mem_erase.mp (Finset.mem_powerset.mp hB₁ hw)).1 rfl
            have hw₂ : w ∉ B₂ := fun hw =>
              (Finset.mem_erase.mp (Finset.mem_powerset.mp hB₂ hw)).1 rfl
            have hErase := congrArg (fun S => S.erase w) hEq
            simpa [Finset.erase_insert hw₁, Finset.erase_insert hw₂] using hErase
          · intro A hA
            have hwA : w ∈ A := (Finset.mem_filter.mp hA).2
            refine ⟨A.erase w, ?_, Finset.insert_erase hwA⟩
            rw [Finset.mem_powerset]
            intro v hv
            exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv).1, Finset.mem_univ v⟩
          · intro B hB
            have hwB : w ∉ B := fun hw =>
              (Finset.mem_erase.mp (Finset.mem_powerset.mp hB hw)).1 rfl
            have hCompl : (Finset.univ.erase w) \ B = Finset.univ \ insert w B := by
              ext v
              simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true,
                Finset.mem_insert, true_and, not_or]
            simp only [factorTerm, of_apply, Finset.prod_insert hwB, hCompl, mul_assoc]

private theorem sum_forced_expand {T W : Type*} [Fintype W] [DecidableEq W]
    (K C : W → Matrix T T ℝ) (i j : T) :
    (∑ w : W, C w i j * ∏ v ∈ Finset.univ.erase w, K v i j) =
      ∑ A : Finset W, (A.card : ℝ) * factorTerm K C A i j := by
  calc
    (∑ w : W, C w i j * ∏ v ∈ Finset.univ.erase w, K v i j)
        = ∑ w : W, ∑ A ∈ (Finset.univ : Finset (Finset W)).filter (fun A => w ∈ A),
            factorTerm K C A i j := by
          refine Finset.sum_congr rfl fun w _ => forced_prod_expand K C w i j
    _ = ∑ w : W, ∑ A : Finset W, if w ∈ A then factorTerm K C A i j else 0 := by
          refine Finset.sum_congr rfl fun w _ => Finset.sum_filter _ _
    _ = ∑ A : Finset W, ∑ w : W, if w ∈ A then factorTerm K C A i j else 0 := Finset.sum_comm
    _ = ∑ A : Finset W, (A.card : ℝ) * factorTerm K C A i j := by
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

/-- The sum of single-clique terms is less than or equal to `d` times the quadratic form of the full product. -/
theorem total {T W : Type*} [Fintype T] [DecidableEq T] [Fintype W] [DecidableEq W]
    {d : ℕ} (K C : W → Matrix T T ℝ)
    (hKC : ∀ w, (K w - C w).PosSemidef)
    (hC : ∀ w, (C w).PosSemidef)
    (s : T → Finset W)
    (hs : ∀ i, (s i).card ≤ d)
    (hsupp : ∀ i w, w ∉ s i → ∀ j, C w i j = 0)
    (a : T → ℝ) :
    (∑ w : W, ∑ i : T, ∑ j : T,
        a i * a j * (C w i j * ∏ v ∈ Finset.univ.erase w, K v i j)) ≤
      (d : ℝ) * ∑ i : T, ∑ j : T, a i * a j * ∏ v : W, K v i j := by
  let Q : Finset W → ℝ := fun A => ∑ i : T, ∑ j : T, a i * a j * factorTerm K C A i j
  have hLHS :
      (∑ w : W, ∑ i : T, ∑ j : T,
          a i * a j * (C w i j * ∏ v ∈ Finset.univ.erase w, K v i j)) =
        ∑ A : Finset W, (A.card : ℝ) * Q A := by
    calc
      (∑ w : W, ∑ i : T, ∑ j : T,
          a i * a j * (C w i j * ∏ v ∈ Finset.univ.erase w, K v i j))
          = ∑ i : T, ∑ w : W, ∑ j : T,
              a i * a j * (C w i j * ∏ v ∈ Finset.univ.erase w, K v i j) := Finset.sum_comm
      _ = ∑ i : T, ∑ j : T, ∑ w : W,
            a i * a j * (C w i j * ∏ v ∈ Finset.univ.erase w, K v i j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : T, ∑ j : T,
            a i * a j * (∑ w : W, C w i j * ∏ v ∈ Finset.univ.erase w, K v i j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.mul_sum]
      _ = ∑ i : T, ∑ j : T,
            a i * a j * (∑ A : Finset W, (A.card : ℝ) * factorTerm K C A i j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [sum_forced_expand K C i j]
      _ = ∑ i : T, ∑ j : T, ∑ A : Finset W,
            (A.card : ℝ) * (a i * a j * factorTerm K C A i j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun A _ => by ring
      _ = ∑ i : T, ∑ A : Finset W, ∑ j : T,
            (A.card : ℝ) * (a i * a j * factorTerm K C A i j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ A : Finset W, ∑ i : T, ∑ j : T,
            (A.card : ℝ) * (a i * a j * factorTerm K C A i j) := Finset.sum_comm
      _ = ∑ A : Finset W, (A.card : ℝ) * Q A := by
            refine Finset.sum_congr rfl fun A _ => ?_
            simp only [Q, Finset.mul_sum]
  have hRHS :
      (d : ℝ) * (∑ i : T, ∑ j : T, a i * a j * ∏ v : W, K v i j) =
        ∑ A : Finset W, (d : ℝ) * Q A := by
    calc
      (d : ℝ) * (∑ i : T, ∑ j : T, a i * a j * ∏ v : W, K v i j)
          = (d : ℝ) * (∑ i : T, ∑ j : T, a i * a j * ∑ A : Finset W, factorTerm K C A i j) := by
            congr 1
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [full_prod_expand K C i j]
      _ = (d : ℝ) * (∑ i : T, ∑ j : T, ∑ A : Finset W, a i * a j * factorTerm K C A i j) := by
            congr 1
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
      _ = (d : ℝ) * (∑ i : T, ∑ A : Finset W, ∑ j : T, a i * a j * factorTerm K C A i j) := by
            congr 1
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = (d : ℝ) * (∑ A : Finset W, Q A) := by
            congr 1
            exact Finset.sum_comm
      _ = ∑ A : Finset W, (d : ℝ) * Q A := Finset.mul_sum _ _ _
  rw [hLHS, hRHS]
  refine Finset.sum_le_sum fun A _ => ?_
  by_cases hCard : A.card ≤ d
  · have hQ : 0 ≤ Q A := quadratic_nonneg (factorTerm_posSemidef hKC hC A) a
    have hCast : (A.card : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hCard
    exact mul_le_mul_of_nonneg_right hCast hQ
  · have hGt : d < A.card := Nat.lt_of_not_ge hCard
    have hZero : Q A = 0 := by
      simp only [Q]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [factorTerm_eq_zero_of_lt_card hs hsupp hGt i j, mul_zero]
    simp [hZero]

#print axioms quadratic_nonneg
#print axioms posSemidef_hadamard
#print axioms posSemidef_entrywiseProd
#print axioms total

end

end TensorBudget
