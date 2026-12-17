import RootSpan
import SmallSupport

/-!
# A lower bound for semidefinite factorizations with symmetry

Even permutations act on solutions. Orthogonal congruences give this action on one factor.
Each trace test of a small factor pulls back to a sum of squares from one specified subspace.
-/

namespace EquivariantPSD
open Equiv EvenMoves Matrix Finset

noncomputable section
variable {V X Ω I : Type} [Fintype V] [DecidableEq V] [Fintype X]
  [Fintype I] [DecidableEq I]

private def action (τ : Perm V →* Perm X) : Perm V →* Module.End ℝ (X → ℝ) where
  toFun g := LinearMap.funLeft ℝ ℝ (τ g⁻¹)
  map_one' := by
    ext f x
    simp [LinearMap.funLeft]
  map_mul' g h := by
    ext f x
    simp [LinearMap.funLeft]

/-- Nonnegativity on the specified squares implies nonnegativity on the matrix test. -/
theorem trace_nonneg {k : ℕ} (hcard : 4*k + 1 ≤ Fintype.card V)
    (τ : Perm V →* Perm X) (p : Ω → X) (W : Submodule ℝ (Ω → ℝ))
    (hlocal : ∀ S : Finset V, S.card ≤ 4*k → ∀ f : X → ℝ,
      (∀ g ∈ stabilizer S, ∀ x, f (τ g x) = f x) → f ∘ p ∈ W)
    (μ : (Ω → ℝ) →ₗ[ℝ] ℝ) (hpos : ∀ f ∈ W, 0 ≤ μ (f ^ 2))
    (A : X → Matrix I I ℝ) (hA : ∀ x, (A x).PosSemidef)
    (he : ∀ g : Perm V, Perm.sign g = 1 →
      ∃ R : Matrix I I ℝ, Rᵀ * R = 1 ∧ R * Rᵀ = 1 ∧
        ∀ x, A (τ g x) = R * A x * Rᵀ)
    (hd : Fintype.card I ^ 2 < 2^k) (B : Matrix I I ℝ) (hB : B.PosSemidef) :
    0 ≤ μ (fun ω => Matrix.trace (A (p ω) * B)) := by
  obtain ⟨U,hdim,hinv,hrep⟩ := root_span τ A hA he
  have hs : Stable (action τ) ∅ U := by
    intro g hg f hf
    exact hinv _ (by rw [Perm.sign_inv]; exact hg.1) f hf
  have hsmall := small_support (action τ) hcard U hs (hdim.trans_lt hd)
  have hsub : U ≤ W.comap (LinearMap.funLeft ℝ ℝ p) := by
    refine hsmall.trans (Submodule.span_le.mpr ?_)
    rintro f ⟨_,S,hS,hf⟩
    refine hlocal S hS f ?_
    intro g hg x
    have h := hf g⁻¹ ((stabilizer S).inv_mem hg)
    change (fun z => f (τ (g⁻¹)⁻¹ z)) = f at h
    rw [inv_inv] at h
    exact congrFun h x
  obtain ⟨q,hq,ht⟩ := hrep B hB
  have hfun : (fun ω => Matrix.trace (A (p ω) * B)) = ∑ i, ∑ j, (q i j ∘ p)^2 := by
    funext ω
    simp only [ht, Finset.sum_apply, Pi.pow_apply, Function.comp_apply]
  rw [hfun,map_sum]
  refine sum_nonneg fun i _ => ?_
  rw [map_sum]
  exact sum_nonneg fun j _ => hpos _ (hsub (hq i j))

#print axioms trace_nonneg
end
end EquivariantPSD
