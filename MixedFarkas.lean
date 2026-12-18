import OrbitCone

/-!
# A mixed finite alternative

The cone constraints and the strict tests give one normalized certificate.
-/

open scoped BigOperators Matrix

namespace MixedFarkas

open Finset

noncomputable section

/-- Each feasible direction has a nonpositive test.
A convex combination of tests belongs to the negative cone of constraints. -/
theorem mixed_alternative {E I J : Type} [Fintype E] [Fintype I] [Fintype J]
    (g : I → E → ℝ) (h : J → E → ℝ)
    (halt : ∀ d : E → ℝ, (∀ i, 0 ≤ g i ⬝ᵥ d) → ∃ j, h j ⬝ᵥ d ≤ 0) :
    ∃ (a : I → ℝ) (p : J → ℝ),
      (∀ i, 0 ≤ a i) ∧ (∀ j, 0 ≤ p j) ∧
      ∑ j, p j = 1 ∧
      ∀ e, (∑ j, p j * h j e) + ∑ i, a i * g i e = 0 := by
  classical
  let N := E ⊕ Unit
  let K := J ⊕ I
  let A : Matrix Unit N ℝ := fun _ _ => 0
  let c : N → ℝ
    | .inl _ => 0
    | .inr _ => 1
  let D : Matrix N K ℝ
    | .inl e, .inl j => h j e
    | .inl e, .inr i => g i e
    | .inr _, .inl _ => 1
    | .inr _, .inr _ => 0
  obtain ⟨y, w, z, hw, hzA, hzD, hzl1, heq, _, _, _⟩ :=
    OrbitCone.orbit_cone_minimax A c D
  let d : E → ℝ := fun e => -z (.inl e)
  have hgd : ∀ i, 0 ≤ g i ⬝ᵥ d := by
    intro i
    have hi := hzD (.inr i)
    change (∑ x : N, D x (.inr i) * z x) ≤ 0 at hi
    dsimp only [N] at hi
    rw [Fintype.sum_sum_type] at hi
    simp only [D, zero_mul, Fintype.sum_unique, add_zero] at hi
    simp only [d, dotProduct, mul_neg, sum_neg_distrib, neg_nonneg]
    simpa using hi
  obtain ⟨j, hj⟩ := halt d hgd
  have hjD := hzD (.inl j)
  change (∑ x : N, D x (.inl j) * z x) ≤ 0 at hjD
  dsimp only [N] at hjD
  rw [Fintype.sum_sum_type] at hjD
  simp only [D, one_mul, Fintype.sum_unique] at hjD
  have hj' : 0 ≤ ∑ e, h j e * z (.inl e) := by
    simpa [d, dotProduct, sum_neg_distrib] using neg_nonneg.mpr hj
  have hunit : z (.inr ()) ≤ 0 := by linarith
  have hdot : c ⬝ᵥ z = z (.inr ()) := by
    change (∑ x : N, c x * z x) = z (.inr ())
    dsimp only [N]
    rw [Fintype.sum_sum_type]
    simp [c]
  have hnorm0 : ‖EqualityOrbit.reweight A c y - D *ᵥ w‖ = 0 := by
    have hzero : 0 ≤ z (.inr ()) := by
      rw [← hdot, ← heq]
      exact norm_nonneg _
    rw [heq, hdot]
    exact le_antisymm hunit hzero
  have hres : EqualityOrbit.reweight A c y - D *ᵥ w = 0 := norm_eq_zero.mp hnorm0
  let a : I → ℝ := fun i => w (.inr i)
  let p : J → ℝ := fun j => w (.inl j)
  refine ⟨a, p, fun i => hw (.inr i), fun j => hw (.inl j), ?_, ?_⟩
  · have hu := congrFun hres (.inr ())
    change (c (.inr ()) + (∑ x : Unit, A x (.inr ()) * y x)) -
      (∑ x : K, D (.inr ()) x * w x) = 0 at hu
    dsimp only [K] at hu
    rw [Fintype.sum_sum_type] at hu
    simp only [D, c, A, zero_mul, sum_const_zero, add_zero, one_mul,
      Fintype.sum_unique, sub_eq_zero] at hu
    simpa [p] using hu.symm
  · intro e
    have he := congrFun hres (.inl e)
    change (c (.inl e) + (∑ x : Unit, A x (.inl e) * y x)) -
      (∑ x : K, D (.inl e) x * w x) = 0 at he
    dsimp only [K] at he
    rw [Fintype.sum_sum_type] at he
    simp only [D, c, A, zero_mul, sum_const_zero, add_zero, zero_sub,
      neg_eq_zero] at he
    change (∑ j, p j * h j e) + ∑ i, a i * g i e = 0
    dsimp only [p, a]
    rw [← he]
    congr 1 <;> apply sum_congr rfl <;> intro x _ <;> ring

#print axioms mixed_alternative

end

end MixedFarkas
