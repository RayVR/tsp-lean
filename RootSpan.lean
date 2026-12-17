import RootAction
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The span of PSD root entries

Root entries give a small function space. Each permutation with positive sign maps this space to itself.
-/

namespace EquivariantPSD

open Matrix Finset

noncomputable section

variable {V X I : Type} [Fintype V] [DecidableEq V] [Fintype X]
  [Fintype I] [DecidableEq I]

/-- PSD root entries give an invariant space and a square representation of each PSD test. -/
theorem root_span (τ : Equiv.Perm V →* Equiv.Perm X) (A : X → Matrix I I ℝ)
    (hA : ∀ x, (A x).PosSemidef)
    (he : ∀ g : Equiv.Perm V, Equiv.Perm.sign g = 1 →
      ∃ R : Matrix I I ℝ, Rᵀ * R = 1 ∧ R * Rᵀ = 1 ∧
        ∀ x, A (τ g x) = R * A x * Rᵀ) :
    ∃ U : Submodule ℝ (X → ℝ),
      Module.finrank ℝ U ≤ Fintype.card I ^ 2 ∧
      (∀ g : Equiv.Perm V, Equiv.Perm.sign g = 1 →
        ∀ f ∈ U, (fun x => f (τ g x)) ∈ U) ∧
      ∀ B : Matrix I I ℝ, B.PosSemidef →
        ∃ p : I → I → X → ℝ,
          (∀ i j, p i j ∈ U) ∧
          ∀ x, Matrix.trace (A x * B) = ∑ i, ∑ j, (p i j x) ^ 2 := by
  let q : I × I → X → ℝ := fun ij x => (hA x).sqrt ij.1 ij.2
  let U : Submodule ℝ (X → ℝ) := Submodule.span ℝ (Set.range q)
  have hq (i j : I) : q (i, j) ∈ U :=
    Submodule.subset_span (Set.mem_range_self (i, j))
  have hdim : Module.finrank ℝ U ≤ Fintype.card I ^ 2 := by
    calc
      Module.finrank ℝ U ≤ (Set.range q).toFinset.card :=
        finrank_span_le_card (Set.range q)
      _ = Fintype.card (Set.range q) := Set.toFinset_card _
      _ ≤ Fintype.card (I × I) := Fintype.card_range_le q
      _ = Fintype.card I ^ 2 := by simp [pow_two]
  have hinvariant : ∀ g : Equiv.Perm V, Equiv.Perm.sign g = 1 →
      ∀ f ∈ U, (fun x => f (τ g x)) ∈ U := by
    intro g hg
    obtain ⟨R, hRtR, hRRt, hconj⟩ := he g hg
    have hgen (ij : I × I) : (fun x => q ij (τ g x)) ∈ U := by
      have hsqrt (x : X) : (hA (τ g x)).sqrt = R * (hA x).sqrt * Rᵀ :=
        sqrt_conjugate (hA (τ g x)) (hA x) hRtR hRRt (hconj x)
      have hfun : (fun x => q ij (τ g x)) =
          ∑ b : I, ∑ a : I, (R ij.1 a * Rᵀ b ij.2) • q (a, b) := by
        funext x
        rw [show q ij (τ g x) = (hA (τ g x)).sqrt ij.1 ij.2 by rfl, hsqrt]
        simp only [mul_apply, Pi.smul_apply, smul_eq_mul, q, Finset.sum_apply]
        apply sum_congr rfl
        intro b _
        rw [sum_mul]
        apply sum_congr rfl
        intro a _
        ring
      rw [hfun]
      exact sum_mem fun b _ => sum_mem fun a _ => U.smul_mem _ (hq a b)
    intro f hf
    refine Submodule.span_induction (p := fun f _ => (fun x => f (τ g x)) ∈ U)
      (fun f hf => ?_) U.zero_mem (fun f k _ _ hf hk => ?_)
      (fun c f _ hf => ?_) hf
    · obtain ⟨ij, rfl⟩ := hf
      exact hgen ij
    · simpa only [Pi.add_apply] using U.add_mem hf hk
    · simpa only [Pi.smul_apply] using U.smul_mem c hf
  refine ⟨U, hdim, hinvariant, ?_⟩
  intro B hB
  let p : I → I → X → ℝ := fun i j x => ((hA x).sqrt * hB.sqrt) i j
  have hp (i j : I) : p i j ∈ U := by
    have hfun : p i j = ∑ k : I, (hB.sqrt k j) • q (i, k) := by
      funext x
      simp only [p, mul_apply, Pi.smul_apply, smul_eq_mul, q, Finset.sum_apply]
      apply sum_congr rfl
      intro k _
      ring
    rw [hfun]
    exact sum_mem fun k _ => U.smul_mem _ (hq i k)
  refine ⟨p, hp, ?_⟩
  intro x
  simpa only [p] using trace_mul_eq_sum_sq (hA x) hB

#print axioms root_span

end

end EquivariantPSD
