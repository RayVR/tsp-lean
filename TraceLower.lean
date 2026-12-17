import InvariantTrace
import TraceCongruence
import OrthogonalAction

/-!
# A dimension bound for a trace certificate

A finite matrix group gives the action on the solution factors.
The action includes each even permutation of the labels.
-/

namespace EquivariantPSD
open Equiv EvenMoves Matrix

noncomputable section
variable {V X Ω I G : Type} [Fintype V] [DecidableEq V] [Fintype X]
  [Fintype I] [DecidableEq I] [Group G] [Fintype G]

/-- A lower bound above the linear test value requires a large factor. -/
theorem trace_lower {k : ℕ} (hcard : 4*k + 1 ≤ Fintype.card V)
    (τ : Perm V →* Perm X) (p : Ω → X) (W : Submodule ℝ (Ω → ℝ))
    (hlocal : ∀ S : Finset V, S.card ≤ 4*k → ∀ f : X → ℝ,
      (∀ g ∈ stabilizer S, ∀ x, f (τ g x) = f x) → f ∘ p ∈ W)
    (μ : (Ω → ℝ) →ₗ[ℝ] ℝ) (hn : μ 1 = 1) (hpos : ∀ f ∈ W, 0 ≤ μ (f ^ 2))
    (F : X → ℝ) (L a : ℝ) (hL : μ (F ∘ p) < L) (ha : 0 ≤ a)
    (R : G →* Matrix I I ℝ) (A : X → Matrix I I ℝ) (hA : ∀ x, (A x).PosSemidef)
    (he : ∀ g : Perm V, Perm.sign g = 1 →
      ∃ h : G, ∀ x, A (τ g x) = R h * A x * (R h)ᵀ)
    (B : Matrix I I ℝ) (hB : B.PosSemidef)
    (hslack : ∀ x, F x - L = a + Matrix.trace (A x * B)) :
    2^k ≤ Fintype.card I ^ 2 := by
  by_contra! hd
  obtain ⟨S,T,hTS,_,ho⟩ := exists_orthogonal_coordinates R
  have hb : (Tᵀ * B * T).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hB.conjTranspose_mul_mul_same T
  have htrace := trace_nonneg hcard τ p W hlocal μ hpos (fun x => S * A x * Sᵀ)
    (fun x => (congruence_trace hTS (hA x) hB).1) (by
      intro g hg
      obtain ⟨h,hh⟩ := he g hg
      refine ⟨_,(ho h).1,(ho h).2,fun x => ?_⟩
      dsimp only
      rw [hh]
      exact action_congruence hTS) hd _ hb
  have heq : (fun ω => Matrix.trace (S * A (p ω) * Sᵀ * (Tᵀ * B * T))) =
      F ∘ p - L • (1 : Ω → ℝ) - a • (1 : Ω → ℝ) := by
    funext ω
    rw [(congruence_trace hTS (hA (p ω)) hB).2.2]
    simp only [Pi.sub_apply,Function.comp_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,
      mul_one,hslack,add_sub_cancel_left]
  rw [heq,map_sub,map_sub,map_smul,map_smul,hn,smul_eq_mul,smul_eq_mul] at htrace
  linarith

#print axioms trace_lower
end
end EquivariantPSD
