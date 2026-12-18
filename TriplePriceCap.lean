import TriangleMeasure

/-!
# A triple price cap

A local error bound on each cheap triple through one vertex gives a strict lower bound for the total error.
-/

namespace HalfCuts

open Finset FractionalCuts

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {U : V → V → V → ℝ}

/-- The total error exceeds the positive local bound on cheap triples. -/
theorem triple_price_cap
    (hu : TripleWeights U) (f : V → V → ℕ)
    (hcost : objective (fun a b ↦ (f a b : ℝ)) (used U) < 2)
    (e : V → V → V → ℝ) (he : ∀ a b c, 0 ≤ e a b c)
    (i : V) (R : ℝ) (hR : 0 < R)
    (hlocal : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      (i = a ∨ i = b ∨ i = c) → f a b + f a c + f b c < 3 → R ≤ e a b c) :
    R < weigh U e := by
  let p : V → V → V → ℝ := fun a b c ↦
    (f a b : ℝ) + f a c + f b c
  have hp (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      R * (hits {i} a b c : ℝ) ≤ e a b c + (R / 3) * p a b c := by
    by_cases hi : i = a ∨ i = b ∨ i = c
    · have hhits : hits {i} a b c = 1 := by
        rcases hi with hi | hi | hi
        · subst a
          simp [hits, hab, hac, Ne.symm hab, Ne.symm hac]
        · subst b
          simp [hits, hab, hbc, Ne.symm hab, Ne.symm hbc]
        · subst c
          simp [hits, hac, hbc, Ne.symm hac, Ne.symm hbc]
      rw [hhits]
      norm_num
      by_cases hcheap : f a b + f a c + f b c < 3
      · have hl := hlocal a b c hab hac hbc hi hcheap
        have hp0 : 0 ≤ p a b c := by
          unfold p
          positivity
        have hterm : 0 ≤ (R / 3) * p a b c :=
          mul_nonneg (div_nonneg hR.le (by norm_num)) hp0
        linarith
      · have hthree : 3 ≤ f a b + f a c + f b c := by omega
        have hthreeReal : (3 : ℝ) ≤ p a b c := by
          unfold p
          exact_mod_cast hthree
        have hmul := mul_le_mul_of_nonneg_left hthreeReal
          (div_nonneg hR.le (by norm_num : (0 : ℝ) ≤ 3))
        have hpay : R ≤ (R / 3) * p a b c := by
          nlinarith
        linarith [he a b c]
    · push_neg at hi
      have hhits : hits {i} a b c = 0 := by
        simp [hits, hi.1, hi.2.1, hi.2.2, eq_comm]
      rw [hhits]
      norm_num
      have hp0 : 0 ≤ p a b c := by
        unfold p
        positivity
      have hterm : 0 ≤ (R / 3) * p a b c :=
        mul_nonneg (div_nonneg hR.le (by norm_num)) hp0
      linarith [he a b c]
  have hw := weigh_le_distinct hu hp
  have hleft : weigh U (fun a b c ↦ R * (hits {i} a b c : ℝ)) = 3 * R := by
    rw [show (fun a b c ↦ R * (hits {i} a b c : ℝ)) =
        R • (fun a b c ↦ (hits {i} a b c : ℝ)) by
      funext a b c
      simp]
    rw [map_smul, smul_eq_mul, weigh_hits hu]
    simp
    ring
  have hright : weigh U (fun a b c ↦ e a b c + (R / 3) * p a b c) =
      weigh U e + R * objective (fun a b ↦ (f a b : ℝ)) (used U) := by
    rw [show (fun a b c ↦ e a b c + (R / 3) * p a b c) =
        e + (R / 3) • p by
      funext a b c
      simp]
    rw [map_add, map_smul, smul_eq_mul]
    have hper := weigh_perimeter hu (fun a b ↦ (f a b : ℝ))
    change weigh U p = 3 * objective (fun a b ↦ (f a b : ℝ)) (used U) at hper
    rw [hper]
    ring
  rw [hleft, hright] at hw
  nlinarith

#print axioms triple_price_cap

end
end HalfCuts
