import CutParityLaw

/-!
# The triangular four-port region

One more XOR bound restricts the feasible region to a triangle.
-/

namespace CutParityLaw

open Finset

noncomputable section

/-- The three vertices of the smaller boundary region. -/
def corner (i : Fin 3) (s : Fin 4) (_b : Bool) : ℝ :=
  if i = 0 then
    if s = 0 ∨ s = 1 ∨ s = 2 then 1 / 6 else 0
  else if i = 1 then
    if s = 1 then 1 / 3 else if s = 3 then 1 / 6 else 0
  else if s = 0 then 1 / 3 else if s = 3 then 1 / 6 else 0

private theorem xorMass_zero_three (w : Fin 4 → Bool → ℝ) :
    xorMass w 0 3 = stateMass w 1 + stateMass w 2 := by
  simp [xorMass,stateMass,stateBit,baseBit,Fin.sum_univ_four,Fintype.sum_bool]

private theorem corner_nonneg (i : Fin 3) (s : Fin 4) (b : Bool) :
    0 ≤ corner i s b := by
  unfold corner
  positivity

/-- The smaller boundary region is the convex hull of three explicit vertices. -/
theorem triangle_iff {w : Fin 4 → Bool → ℝ} :
    Complementary w ∧ FeasibleRegion w ∧ xorMass w 0 3 ≤ 2 / 3 ↔
      ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
        ∀ s b, w s b = α * corner 0 s b + β * corner 1 s b + γ * corner 2 s b := by
  constructor
  · rintro ⟨hc,hr,h03⟩
    have hm := (feasibleRegion_iff_moments_of_complementary hc).mp hr
    have h02 := hm.2.2.2
    rw [xorMass_zero_two] at h02
    rw [xorMass_zero_three] at h03
    have hp0 : 0 ≤ stateMass w 0 := by
      unfold stateMass
      exact sum_nonneg fun b _ => hr.1.1 0 b
    have hp1 : 0 ≤ stateMass w 1 := by
      unfold stateMass
      exact sum_nonneg fun b _ => hr.1.1 1 b
    have hp2 : 0 ≤ stateMass w 2 := by
      unfold stateMass
      exact sum_nonneg fun b _ => hr.1.1 2 b
    have hsum : stateMass w 0 + stateMass w 1 = 2 / 3 := hr.2.1
    have htotal : stateMass w 0 + stateMass w 1 + stateMass w 2 + stateMass w 3 = 1 := by
      simpa [Fin.sum_univ_four] using hr.1.2
    let α : ℝ := 3 * stateMass w 2
    let β : ℝ := (3 / 2) * (stateMass w 1 - stateMass w 2)
    let γ : ℝ := (3 / 2) * (stateMass w 0 - stateMass w 2)
    have hα : 0 ≤ α := by dsimp [α]; linarith
    have hβ : 0 ≤ β := by dsimp [β]; linarith
    have hγ : 0 ≤ γ := by dsimp [γ]; linarith
    have hsumα : α + β + γ = 1 := by dsimp [α,β,γ]; linarith
    refine ⟨α,β,γ,hα,hβ,hγ,hsumα,?_⟩
    have hmass (s : Fin 4) (b : Bool) : stateMass w s = 2 * w s b := by
      cases b <;> simp [stateMass,Fintype.sum_bool,hc s] <;> ring
    intro s b
    fin_cases s <;> cases b <;>
      simp [corner,α,β,γ] <;>
      linarith [hmass 0 false,hmass 1 false,hmass 2 false,hmass 3 false,
        hmass 0 true,hmass 1 true,hmass 2 true,hmass 3 true]
  · rintro ⟨α,β,γ,hα,hβ,hγ,hsum,hw⟩
    have he : w = fun s b =>
        α * corner 0 s b + β * corner 1 s b + γ * corner 2 s b := by
      funext s b
      exact hw s b
    subst w
    have hc : Complementary (fun s b =>
        α * corner 0 s b + β * corner 1 s b + γ * corner 2 s b) := by
      intro s
      rfl
    refine ⟨hc,?_,?_⟩
    · refine ⟨⟨?_,?_⟩,?_,?_⟩
      · intro s b
        exact add_nonneg (add_nonneg (mul_nonneg hα (corner_nonneg 0 s b))
          (mul_nonneg hβ (corner_nonneg 1 s b)))
          (mul_nonneg hγ (corner_nonneg 2 s b))
      · simp [stateMass,corner,Fin.sum_univ_four,Fintype.sum_bool]
        linarith
      · simp [stateMass,corner,Fintype.sum_bool]
        linarith
      · simp [stateMass,corner,Fintype.sum_bool]
        linarith
    · rw [xorMass_zero_three]
      simp [stateMass,corner,Fintype.sum_bool]
      linarith

#print axioms triangle_iff

end

end CutParityLaw
