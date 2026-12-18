import TriplePriceCap
import PricePerimeter

/-!
# Residual prices on triples of small perimeter

A perimeter of one pays one third of the local price.
A perimeter of two pays two thirds.
The triangle error pays the rest.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {U : V → V → V → ℝ}

/-- A bound on the distance plus one adjustment limits each positive adjustment. -/
theorem adjusted_leaf_cap (hu : TripleWeights U) {k : ℕ}
    (L : Multiset (Finset V)) (q : V → ℕ) (s : V → ℝ) (f : V → V → ℕ)
    (hf : objective (fun i j => (f i j : ℝ)) (used U) < 2)
    (hc : ∀ i j, (armError k q (lengthSum L) i j : ℝ) + lengthSum L i j + s i + s j =
      2 * k * (f i j : ℝ))
    (W B : ℝ) (hW : ∀ i, -W ≤ s i)
    (hB : ∀ i j, (lengthSum L i j : ℝ) + s i ≤ B)
    (hlo : W + 2 * weigh U (triError k q (lengthSum L)) / 3 < k)
    (hhi : B + weigh U (triError k q (lengthSum L)) / 3 < 2*k)
    (i : V) : s i ≤ weigh U (triError k q (lengthSum L)) := by
  by_contra! hi
  let R := min (s i) (min (3*((k : ℝ) - W)/2) (3*(2*k - B)))
  have hh : weigh U (triError k q (lengthSum L)) < R :=
    lt_min hi (lt_min (by linarith only [hlo]) (by linarith only [hhi]))
  have hr := lt_of_le_of_lt (error_nonneg hu k q (lengthSum L)) hh
  have h1 : R ≤ s i := min_le_left _ _
  have h2 : R ≤ min (3*((k : ℝ) - W)/2) (3*(2*k - B)) := min_le_right _ _
  obtain ⟨h2a,h2b⟩ := le_min_iff.mp h2
  apply (not_lt_of_gt hh)
  refine triple_price_cap hu f hf _ (triError_nonneg _ _ _) i R hr ?_
  intro a b c _ _ _ hmem hp
  have h := price_perimeter k L q s f hc W B hW hB a b c
  let F := f a b + f a c + f b c
  rw [← Nat.cast_add,← Nat.cast_add]
  rcases (show F = 0 ∨ F = 1 ∨ F = 2 by unfold F; omega) with hF | hF | hF
  · have ht : s i ≤ max (s a) 0 + max (s b) 0 + max (s c) 0 := by
      have hma := le_max_left (s a) 0
      have hmb := le_max_left (s b) 0
      have hmc := le_max_left (s c) 0
      have ha := le_max_right (s a) 0
      have hb := le_max_right (s b) 0
      have hc' := le_max_right (s c) 0
      rcases hmem with hmem | hmem | hmem <;> rw [hmem] <;>
        linarith only [hma,hmb,hmc,ha,hb,hc']
    unfold F at hF
    rw [hF,Nat.cast_zero,mul_zero,add_zero]
    exact (h1.trans ht).trans (h.1 hF)
  · unfold F at hF
    rw [hF,Nat.cast_one]
    linarith only [h2a,(h.2.1 hF).1]
  · unfold F at hF
    rw [hF,Nat.cast_ofNat]
    linarith only [h2b,h.2.2.1 hF]

#print axioms adjusted_leaf_cap


end
end HalfCuts
