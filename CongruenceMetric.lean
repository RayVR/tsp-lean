import Mathlib.Data.Real.StarOrdered
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-!
# An invariant positive definite form

A finite-group representation preserves the sum of its pulled-back Euclidean
forms.
-/

namespace EquivariantPSD

open Matrix

noncomputable section

variable {G I : Type} [Group G] [Fintype G] [Fintype I] [DecidableEq I]

/-- The invariant form of a finite-group representation. -/
def congruenceForm (R : G →* Matrix I I ℝ) : Matrix I I ℝ :=
  ∑ g, (R g)ᵀ * R g

omit [DecidableEq I] in
private theorem transpose_mul_self_posSemidef (A : Matrix I I ℝ) :
    (Aᵀ * A).PosSemidef := by
  simpa [Matrix.conjTranspose, RCLike.star_def] using
    Matrix.posSemidef_conjTranspose_mul_self A

/-- The finite sum contains the identity form and is positive definite. -/
theorem congruenceForm_posDef (R : G →* Matrix I I ℝ) :
    (congruenceForm R).PosDef := by
  classical
  let q : G → Matrix I I ℝ := fun g ↦ (R g)ᵀ * R g
  have hrest : (∑ g ∈ (Finset.univ.erase 1), q g).PosSemidef := by
    apply Finset.sum_induction q (fun A ↦ A.PosSemidef)
    · intro A B hA hB
      exact hA.add hB
    · exact Matrix.PosSemidef.zero
    · intro g _
      exact transpose_mul_self_posSemidef (R g)
  have hsplit := Finset.add_sum_erase Finset.univ q (Finset.mem_univ (1 : G))
  have hone : q 1 = (1 : Matrix I I ℝ) := by simp [q]
  change (∑ g, q g).PosDef
  rw [← hsplit, hone]
  exact Matrix.PosDef.one.add_posSemidef hrest

/-- Each represented group element preserves the finite-sum form. -/
theorem congruenceForm_invariant (R : G →* Matrix I I ℝ) (g : G) :
    (R g)ᵀ * congruenceForm R * R g = congruenceForm R := by
  unfold congruenceForm
  rw [Matrix.mul_sum, Matrix.sum_mul]
  calc
    (∑ h, (R g)ᵀ * ((R h)ᵀ * R h) * R g) =
        ∑ h, (R (h * g))ᵀ * R (h * g) := by
      apply Finset.sum_congr rfl
      intro h _
      rw [R.map_mul, Matrix.transpose_mul]
      simp [mul_assoc]
    _ = ∑ h, (R h)ᵀ * R h :=
      Equiv.sum_comp (Equiv.mulRight g) (fun h ↦ (R h)ᵀ * R h)

/-- Each finite real matrix representation has an invariant positive definite form. -/
theorem exists_invariant_form (R : G →* Matrix I I ℝ) :
    ∃ H : Matrix I I ℝ, H.PosDef ∧ ∀ g, (R g)ᵀ * H * R g = H :=
  ⟨congruenceForm R, congruenceForm_posDef R, congruenceForm_invariant R⟩

#print axioms congruenceForm_posDef
#print axioms congruenceForm_invariant
#print axioms exists_invariant_form

end

end EquivariantPSD
