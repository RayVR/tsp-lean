import AffineWitness
import TracePositive
import TraceLower

/-!
# A feasible point in a small semidefinite lift

Apply the normalized functional to each matrix entry. This gives an affine combination
of solution matrices. The tests against the positive semidefinite cone give a positive semidefinite result.
-/

namespace EquivariantPSD
open Equiv EvenMoves Matrix
noncomputable section

variable {V X I G : Type} [Fintype V] [DecidableEq V] [Fintype X]
  [Fintype I] [DecidableEq I] [Group G] [Fintype G]

/-- One feasible positive semidefinite matrix realizes all affine test values. -/
theorem lift_point {k : ℕ} (hcard : 4*k + 1 ≤ Fintype.card V)
    (τ : Perm V →* Perm X) (W : Submodule ℝ (X → ℝ))
    (hlocal : ∀ S : Finset V, S.card ≤ 4*k → ∀ f : X → ℝ,
      (∀ g ∈ stabilizer S, ∀ x, f (τ g x) = f x) → f ∈ W)
    (μ : (X → ℝ) →ₗ[ℝ] ℝ) (hn : μ 1 = 1) (hpos : ∀ f ∈ W, 0 ≤ μ (f ^ 2))
    (R : G →* Matrix I I ℝ) (A : X → Matrix I I ℝ) (hA : ∀ x, (A x).PosSemidef)
    (he : ∀ g : Perm V, Perm.sign g = 1 →
      ∃ h : G, ∀ x, A (τ g x) = R h * A x * (R h)ᵀ)
    (hd : Fintype.card I ^ 2 < 2^k) :
    ∃ Y : Matrix I I ℝ, Y.PosSemidef ∧
      (∀ l : Matrix I I ℝ →ᵃ[ℝ] ℝ, l Y = μ (l ∘ A)) ∧
      ∀ U : AffineSubspace ℝ (Matrix I I ℝ), (∀ x, A x ∈ U) → Y ∈ U := by
  classical
  obtain ⟨Y,hl,hu⟩ := exists_affine_witness A μ hn
  refine ⟨Y,?_,hl,hu⟩
  apply posSemidef_of_trace_mul_nonneg
  · have hentry (i j) : Y i j = μ (fun x => A x i j) :=
      hl (entryLinearMap ℝ ℝ i j).toAffineMap
    ext i j
    rw [transpose_apply,hentry,hentry]
    congr 1
    funext x
    have hs : (A x)ᵀ = A x := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using (hA x).isHermitian.eq
    exact congrArg (fun M => M i j) hs
  · intro B hB
    have hl' : trace (Y * B) = μ (fun x => trace (A x * B)) :=
      hl (traceMulLinear B).toAffineMap
    rw [hl']
    by_contra! hbad
    apply not_le_of_gt hd
    exact trace_lower hcard τ id W hlocal μ hn hpos (fun x => trace (A x * B)) 0 0 hbad
      le_rfl R A hA he B hB (fun _ => by simp)

#print axioms lift_point
end
end EquivariantPSD
