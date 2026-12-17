import XorMoments

/-!
Expansion makes the local XOR character kernel positive semidefinite.
-/

namespace XorMoments

open Finset XorCharacters
open scoped symmDiff

noncomputable section

variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

/-- Character supports of width at most `d`. -/
abbrev Small (V : Type*) [DecidableEq V] (d : ℕ) := {A : Finset V // A.card ≤ d}

/-- Two small supports differ by a short set of equations. -/
def Related (d : ℕ) (row : I → Finset V) (A B : Small V d) : Prop :=
  Represented d row (A.1 ∆ B.1)

omit [Fintype V] in
private theorem symmDiff_cancel_middle (A B C : Finset V) :
    (A ∆ B) ∆ (B ∆ C) = A ∆ C := by
  ext v
  simp only [Finset.mem_symmDiff]
  tauto

omit [Fintype V] in
private theorem small_symmDiff_card (d : ℕ) (A B : Small V d) :
    (A.1 ∆ B.1).card ≤ 2 * d := by
  apply (card_le_card ?_).trans
    ((card_union_le A.1 B.1).trans (by omega))
  intro v hv
  simp only [Finset.mem_symmDiff] at hv
  rcases hv with hv | hv
  · exact mem_union_left _ hv.1
  · exact mem_union_right _ hv.1

omit [Fintype I] in
/-- The short-representation relation is an equivalence relation. -/
theorem related_equivalence {d : ℕ} {row : I → Finset V} (hexpand : Expands d row) :
    Equivalence (Related d row) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A
    refine ⟨∅, by simp, ?_⟩
    simp [boundary]
  · intro A B
    rintro ⟨S, hS, hboundary⟩
    refine ⟨S, hS, ?_⟩
    rw [symmDiff_comm]
    exact hboundary
  · intro A B C
    rintro ⟨S, hS, hSB⟩ ⟨T, hT, hTC⟩
    let U := S ∆ T
    have hU8 : U.card ≤ 8 * d := by
      apply (card_le_card ?_).trans ((card_union_le S T).trans (by omega))
      intro i hi
      simp only [U, Finset.mem_symmDiff] at hi
      rcases hi with hi | hi
      · exact mem_union_left _ hi.1
      · exact mem_union_right _ hi.1
    have hboundary : boundary row U = A.1 ∆ C.1 := by
      change boundary row (S ∆ T) = A.1 ∆ C.1
      rw [boundary_symmDiff, hSB, hTC, symmDiff_cancel_middle]
    have hU : U.card ≤ 4 * d := by
      calc
        U.card ≤ 2 * (boundary row U).card := hexpand U hU8
        _ = 2 * (A.1 ∆ C.1).card := by rw [hboundary]
        _ ≤ 2 * (2 * d) := Nat.mul_le_mul_left 2 (small_symmDiff_card d A C)
        _ = 4 * d := by ring
    exact ⟨U, hU, hboundary⟩

omit [Fintype I] in
/-- The sign kernel is multiplicative along one equivalence class. -/
theorem mean_cocycle {d : ℕ} {row : I → Finset V} {sign : I → ℝ}
    (hexpand : Expands d row) (hsign : ∀ i, sign i * sign i = 1)
    (A B C : Small V d) (hAB : Related d row A B) (hBC : Related d row B C) :
    mean d row sign (A.1 ∆ C.1) =
      mean d row sign (A.1 ∆ B.1) * mean d row sign (B.1 ∆ C.1) := by
  obtain ⟨S, hS, hSB⟩ := hAB
  obtain ⟨T, hT, hTC⟩ := hBC
  let U := S ∆ T
  have hU8 : U.card ≤ 8 * d := by
    apply (card_le_card ?_).trans ((card_union_le S T).trans (by omega))
    intro i hi
    simp only [U, Finset.mem_symmDiff] at hi
    rcases hi with hi | hi
    · exact mem_union_left _ hi.1
    · exact mem_union_right _ hi.1
  have hboundary : boundary row U = A.1 ∆ C.1 := by
    change boundary row (S ∆ T) = A.1 ∆ C.1
    rw [boundary_symmDiff, hSB, hTC, symmDiff_cancel_middle]
  have hU : U.card ≤ 4 * d := by
    calc
      U.card ≤ 2 * (boundary row U).card := hexpand U hU8
      _ = 2 * (A.1 ∆ C.1).card := by rw [hboundary]
      _ ≤ 2 * (2 * d) := Nat.mul_le_mul_left 2 (small_symmDiff_card d A C)
      _ = 4 * d := by ring
  rw [mean_of_representation hexpand hU hboundary,
    mean_of_representation hexpand hS hSB, mean_of_representation hexpand hT hTC]
  exact signProduct_symmDiff sign hsign S T

private def relatedSetoid {d : ℕ} {row : I → Finset V} (hexpand : Expands d row) :
    Setoid (Small V d) where
  r := Related d row
  iseqv := related_equivalence hexpand

/-- A canonical representative of a local relation class. -/
def root {d : ℕ} {row : I → Finset V} (hexpand : Expands d row) (A : Small V d) : Small V d :=
  @Quotient.out _ (relatedSetoid hexpand) (@Quotient.mk' _ (relatedSetoid hexpand) A)

omit [Fintype I] in
theorem related_root {d : ℕ} {row : I → Finset V} (hexpand : Expands d row)
    (A : Small V d) : Related d row A (root hexpand A) :=
  (related_equivalence hexpand).symm (@Quotient.mk_out _ (relatedSetoid hexpand) A)

omit [Fintype I] in
theorem root_eq_iff_related {d : ℕ} {row : I → Finset V} (hexpand : Expands d row)
    (A B : Small V d) : root hexpand A = root hexpand B ↔ Related d row A B := by
  constructor
  · intro h
    have hAR := related_root hexpand A
    have hBR := related_root hexpand B
    rw [h] at hAR
    exact (related_equivalence hexpand).trans hAR ((related_equivalence hexpand).symm hBR)
  · intro h
    exact congrArg Quotient.out (Quotient.sound h)

omit [Fintype I] [DecidableEq I] [Fintype V] in
private theorem mean_zero_of_not_related {d : ℕ} {row : I → Finset V} {sign : I → ℝ}
    {A B : Small V d} (h : ¬ Related d row A B) :
    mean d row sign (A.1 ∆ B.1) = 0 := by
  rw [mean]
  split_ifs with hrep
  · exact absurd hrep h
  · rfl

omit [Fintype I] in
private theorem kernel_factor {d : ℕ} {row : I → Finset V} {sign : I → ℝ}
    (hexpand : Expands d row) (hsign : ∀ i, sign i * sign i = 1) (A B : Small V d) :
    mean d row sign (A.1 ∆ B.1) =
      if root hexpand A = root hexpand B then
        mean d row sign (A.1 ∆ (root hexpand A).1) *
          mean d row sign (B.1 ∆ (root hexpand B).1) else 0 := by
  by_cases hAB : Related d row A B
  · rw [if_pos ((root_eq_iff_related hexpand A B).2 hAB)]
    have hroot : root hexpand A = root hexpand B := (root_eq_iff_related hexpand A B).2 hAB
    have hAR : Related d row A (root hexpand A) := related_root hexpand A
    have hRB : Related d row (root hexpand A) B := by
      exact (related_equivalence hexpand).symm (by simpa [hroot] using related_root hexpand B)
    have hc := mean_cocycle hexpand hsign A (root hexpand A) B hAR hRB
    rw [symmDiff_comm (root hexpand A).1 B.1] at hc
    simpa [hroot] using hc
  · rw [if_neg (mt (root_eq_iff_related hexpand A B).1 hAB)]
    exact mean_zero_of_not_related hAB

omit [Fintype I] in
/-- Expansion implies positivity of the local character kernel. -/
theorem kernelPositive_of_expands {d : ℕ} {row : I → Finset V} {sign : I → ℝ}
    (hexpand : Expands d row) (hsign : ∀ i, sign i * sign i = 1) :
    KernelPositive d row sign := by
  intro n c A hA
  let As : Fin n → Small V d := fun i => ⟨A i, hA i⟩
  let phase : Fin n → ℝ := fun i =>
    mean d row sign ((As i).1 ∆ (root hexpand (As i)).1)
  let classSum : Small V d → ℝ := fun R =>
    ∑ i : Fin n, if root hexpand (As i) = R then c i * phase i else 0
  rw [show (∑ i : Fin n, ∑ j : Fin n,
      c i * c j * mean d row sign (A i ∆ A j)) =
      ∑ R : Small V d, (classSum R) ^ 2 by
    simp only [classSum, phase, pow_two, Finset.sum_mul, Finset.mul_sum]
    conv_rhs =>
      rw [Finset.sum_comm]
      enter [2, i]
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun (i : Fin n) _ => ?_
    refine Finset.sum_congr rfl fun (j : Fin n) _ => ?_
    rw [kernel_factor hexpand hsign (As i) (As j)]
    by_cases hij : root hexpand (As i) = root hexpand (As j)
    · rw [if_pos hij]
      rw [Fintype.sum_eq_single (root hexpand (As i))]
      · simp [hij, As]
        ring
      · intro R hR
        have hiR : root hexpand (As i) ≠ R := Ne.symm hR
        have hjR : root hexpand (As j) ≠ R := by simpa [hij] using hiR
        simp [hiR, hjR]
    · rw [if_neg hij]
      simp only [mul_zero]
      symm
      apply Finset.sum_eq_zero
      intro R _
      by_cases hiR : root hexpand (As i) = R
      · have hjR : root hexpand (As j) ≠ R := fun h => hij (hiR.trans h.symm)
        simp [hiR, hjR]
      · simp [hiR]]
  exact Finset.sum_nonneg fun R _ => sq_nonneg (classSum R)

omit [Fintype I] in
/-- Expansion gives square positivity on the full degree space. -/
theorem functional_square_nonneg_of_expands
    {d : ℕ} {row : I → Finset V} {sign : I → ℝ}
    (hexpand : Expands d row) (hsign : ∀ i, sign i * sign i = 1)
    (f : (V → Bool) → ℝ) (hf : f ∈ degreeSpace d) :
    0 ≤ functional d row sign (f ^ 2) :=
  functional_square_nonneg (kernelPositive_of_expands hexpand hsign) f hf

omit [Fintype I] in
/-- The pseudoexpectation satisfies each XOR equation. -/
theorem functional_equation {d : ℕ} (hd : 1 ≤ d)
    {row : I → Finset V} {sign : I → ℝ}
    (hexpand : Expands d row) (i : I) :
    functional d row sign (character (row i)) = sign i := by
  rw [functional_character, mean_row hd hexpand]

#print axioms related_equivalence
#print axioms mean_cocycle
#print axioms kernelPositive_of_expands
#print axioms functional_square_nonneg_of_expands
#print axioms functional_equation

end

end XorMoments
