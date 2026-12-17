import PathSplitSquares

/-!
Lagrange interpolation gives a degree bound for the equality indicator of a bounded function.
-/

namespace PathSplitSquares

open Finset

private theorem prod_mem {Ω : Type} (D : DegreeSystem Ω) (k : ℕ)
    (s : Finset ℕ) (f : ℕ → Ω → ℝ) (hf : ∀ j ∈ s, f j ∈ D.space k) :
    (∏ j ∈ s, f j) ∈ D.space (s.card * k) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using D.const_mem 1
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj]
    have hjMem : f j ∈ D.space k := hf j (Finset.mem_insert_self j s)
    have hsMem : (∏ m ∈ s, f m) ∈ D.space (s.card * k) :=
      ih fun m hm => hf m (Finset.mem_insert_of_mem hm)
    have hmul : f j * (∏ m ∈ s, f m) ∈ D.space (k + s.card * k) :=
      D.mul_mem hjMem hsMem
    have hdeg : k + s.card * k ≤ (insert j s).card * k := by
      rw [Finset.card_insert_of_not_mem hj]
      linarith
    exact D.mono hdeg hmul

/-- The equality indicator of a bounded function `a` is in `D.space (B * k)`. -/
theorem count_indicator {Ω : Type} (D : DegreeSystem Ω) (a : Ω → ℕ) (k B i : ℕ)
    (ha : (fun ω => (a ω : ℝ)) ∈ D.space k) (hb : ∀ ω, a ω < B) :
    (fun ω => if a ω = i then (1 : ℝ) else 0) ∈ D.space (B * k) := by
  by_cases hi : i < B
  · let f : ℕ → Ω → ℝ := fun j ω => ((a ω : ℝ) - (j : ℝ)) / ((i : ℝ) - (j : ℝ))
    have hf : ∀ j ∈ (Finset.range B).erase i, f j ∈ D.space k := by
      intro j _
      have hconst : (fun _ : Ω => (j : ℝ)) ∈ D.space k :=
        D.mono (Nat.zero_le k) (D.const_mem (j : ℝ))
      have hsub : (fun ω => (a ω : ℝ)) - (fun _ => (j : ℝ)) ∈ D.space k :=
        (D.space k).sub_mem ha hconst
      have hsmul : (((i : ℝ) - (j : ℝ))⁻¹) •
          ((fun ω => (a ω : ℝ)) - (fun _ => (j : ℝ))) ∈ D.space k :=
        (D.space k).smul_mem _ hsub
      convert hsmul using 1
      funext ω
      simp [f, div_eq_inv_mul]
    have hprod : (∏ j ∈ (Finset.range B).erase i, f j) ∈
        D.space (((Finset.range B).erase i).card * k) :=
      prod_mem D k ((Finset.range B).erase i) f hf
    have hcard : ((Finset.range B).erase i).card * k ≤ B * k := by
      refine Nat.mul_le_mul_right k ?_
      calc
        ((Finset.range B).erase i).card ≤ (Finset.range B).card := Finset.card_erase_le
        _ = B := Finset.card_range B
    have hmem : (∏ j ∈ (Finset.range B).erase i, f j) ∈ D.space (B * k) :=
      D.mono hcard hprod
    have heq : (fun ω => if a ω = i then (1 : ℝ) else 0) =
        ∏ j ∈ (Finset.range B).erase i, f j := by
      funext ω
      rw [Finset.prod_apply]
      by_cases hEq : a ω = i
      · rw [if_pos hEq]
        symm
        refine Finset.prod_eq_one fun j hj => ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have hne : (i : ℝ) - (j : ℝ) ≠ 0 := by
          exact sub_ne_zero.mpr (by exact_mod_cast hji.symm)
        simp [f, hEq, div_self hne]
      · rw [if_neg hEq]
        symm
        refine Finset.prod_eq_zero (i := a ω) ?_ ?_
        · exact Finset.mem_erase.mpr ⟨hEq, Finset.mem_range.mpr (hb ω)⟩
        · simp [f]
    rw [heq]
    exact hmem
  · have hzero : (fun ω => if a ω = i then (1 : ℝ) else 0) = 0 := by
      funext ω
      have hne : a ω ≠ i := Nat.ne_of_lt (lt_of_lt_of_le (hb ω) (Nat.le_of_not_lt hi))
      simp [hne]
    rw [hzero]
    exact (D.space (B * k)).zero_mem

#print axioms count_indicator

end PathSplitSquares
