import LayerMass
import LayerSingleton
import SquarePositive

/-!
One distribution certifies the signed tests and the square tests.
The first tests use singletons. The second tests use the layer means on a quadratic grid.
-/

namespace DirectedGap
open Finset

theorem layer_tests {L t d D B : ℕ} (hL : 2 ≤ L) (hD : 2 ≤ D) (hB : 8 ≤ B)
    (ht : B*t ≤ L) (hd : 1+B*d^2 ≤ L) :
    ∃ μ : (Finset (Fin L) → ℝ) →ₗ[ℝ] ℝ,
      μ 1 = 1 ∧
      (∀ f, (∀ S, 0 ≤ f S) → 0 ≤ μ f) ∧
      (D:ℝ) * μ (fun S => (S.card:ℝ)) ≤ 1 + 64/(B:ℝ) ∧
      ∀ g : Finset (Fin L) → ℝ,
        ((∀ S, S = ∅ ∨ (∃ j : ℕ, S.card = 1+B*j^2) → 1 ≤ g S) ∨
          ∀ S, (D:ℝ)*S.card ≤ g S) →
        (∀ f : Finset (Fin L) → ℝ, (∀ S, 0 ≤ f S) →
          (∃ U : Finset (Fin L), U.card ≤ t ∧ ∀ j ∉ U, f {j} = f ∅) →
          0 ≤ μ (fun S => f S * (g S - 1))) ∧
        ∀ f : Finset (Fin L) → ℝ,
          (∃ p : Polynomial ℝ, p.natDegree ≤ d ∧ ∀ m ≤ L, p.eval (m:ℝ) = layerMean L m f) →
          0 ≤ μ (fun S => (f S)^2 * (g S - 1)) := by
  let m := fun j : ℕ => 1+B*j^2
  have hm (j) (hj : j ∈ range (d+1)) : 1 ≤ m j ∧ m j ≤ L := by
    have hjd := Nat.le_of_lt_succ (mem_range.mp hj)
    exact ⟨Nat.le_add_right _ _, (Nat.add_le_add_left
      (Nat.mul_le_mul_left B (Nat.pow_le_pow_left hjd 2)) 1).trans hd⟩
  obtain ⟨γ,hγ,h0,hs,hpoly⟩ := positive_interpolation d B hB
  obtain ⟨μ,h1,hpos,hcost,happly⟩ :=
    layer_mass L d D hD m γ hm hγ _ (by positivity) hs
  refine ⟨μ,h1,hpos,hcost,?_⟩
  intro g hg
  constructor
  · intro f hf hu
    apply happly g f hg hf
    have h0' : 0 ∈ range (d+1) := by simp
    have hle := single_le_sum (f := fun j => γ j * layerMean L (m j) f)
      (fun j _ => mul_nonneg (hγ j) (layerMean_nonneg hf)) h0'
    have hs' := (layer_singleton hL hB ht f hf hu).trans
      (mul_le_mul_of_nonneg_right h0 (layerMean_nonneg hf))
    simpa [m] using hs'.trans (by simpa [m] using hle :
      γ 0 * layerMean L 1 f ≤ ∑ j ∈ range (d+1), γ j * layerMean L (m j) f)
  · rintro f ⟨p,hp,hmean⟩
    apply happly g (fun S => (f S)^2) hg (fun S => sq_nonneg _)
    have he : p.eval 0 = f ∅ := by
      have h := hmean 0 (Nat.zero_le _)
      simpa [layerMean] using h
    rw [← he]
    refine (hpoly p hp).trans (sum_le_sum ?_)
    intro j hj
    have hj' := (hm j hj).2
    rw [hmean _ hj']
    exact mul_le_mul_of_nonneg_left (layerMean_square hj' f) (hγ j)

#print axioms layer_tests

end DirectedGap
