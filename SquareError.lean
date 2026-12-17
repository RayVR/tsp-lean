import PackingSquares
import MomentCauchy
import PrismSquarePrice
import Mathlib.Data.Real.Sqrt

namespace MatchingFactorial

open Finset

variable {E : Type*} [DecidableEq E]

/-- In a normalized square system, a small pair moment bounds all its multiples. -/
theorem count_le_of_conflict_error {t k : ℕ} {m : Finset E → ℝ} {F : Finset E}
    (h : Localizing.PSD t m) (hn : m ∅ = 1) (ht : 2 ≤ t) (hd : k+1 ≤ 2*t)
    (hk : 1 ≤ k)
    {δ : ℝ} (hc : ∀ B ∈ F.powersetCard (k+1), ∃ e ∈ B, ∃ f ∈ B, e ≠ f ∧ m {e,f} ≤ δ) :
    expectedCount F m ≤ (k : ℝ) + errorPrice k F.card * Real.sqrt δ := by
  have hsmall {B S : Finset E} (hB : B ∈ F.powersetCard (k+1)) (hBS : B ⊆ S)
      (hS : S.card ≤ 2*t) : |m S| ≤ Real.sqrt δ := by
    obtain ⟨e,he,f,hf,hef,hm⟩ := hc B hB
    have hsub : ({e,f} : Finset E) ⊆ S :=
      insert_subset (hBS he) (singleton_subset_iff.mpr (hBS hf))
    have hl := h.abs_sq_le_of_subset hn hsub (by rw [card_pair hef]; exact ht) hS
    exact Real.le_sqrt_of_sq_le (hl.trans hm)
  rw [← mul_one (k : ℝ),← hn]
  apply bound_of_small_moments (polynomial_nonneg h F (MatchingPolynomial.P_nonneg hk)
    (MatchingPolynomial.P_degree hd)) (Real.sqrt_nonneg _)
  · exact fun _ hB => hsmall hB (Subset.refl _) ((mem_powersetCard.mp hB).2.trans_le hd)
  · intro ho e _ B hB
    obtain ⟨j,hj⟩ := Nat.not_odd_iff_even.mp ho
    have hcB := (mem_powersetCard.mp hB).2
    exact hsmall hB (subset_insert _ _) ((card_insert_le _ _).trans (by omega))

#print axioms count_le_of_conflict_error
end MatchingFactorial

namespace PrismSquares

open Finset PrismForest PrismPrice SubtourSquares FractionalCuts LiftedSubtour
open PrismMatching PrismSquarePrice MatchingFactorial

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- A square completion gives a positive objective gap at each nonnegative price. -/
private theorem gap_algebra {A D C a : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (ha : 0 < a)
    (hl : 1 ≤ D + 2*C*Real.sqrt A) :
    a / (a + 4*C^2) ≤ a*A + D := by
  rw [div_le_iff₀ (by positivity)]
  by_cases h : D ≤ 1
  · have hs : 1 ≤ (D + 2*C*Real.sqrt A)^2 := one_le_pow₀ hl
    have he : (a*A + D) * (a + 4*C^2) =
        a * (D + 2*C*Real.sqrt A)^2 + (a * Real.sqrt A - 2*C*D)^2 +
          D*(1-D)*(a+4*C^2) := by
      linear_combination -(a^2+4*a*C^2) * Real.sq_sqrt hA
    rw [he]
    have ht : 0 ≤ D*(1-D)*(a+4*C^2) :=
      mul_nonneg (mul_nonneg hD (sub_nonneg.mpr h)) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hs ha.le,ht,sq_nonneg (a * Real.sqrt A - 2*C*D)]
  · have hg : 1 ≤ a*A+D := by linarith [mul_nonneg ha.le hA]
    exact (show a ≤ a+4*C^2 by nlinarith).trans
      (le_mul_of_one_le_left (by positivity) hg)

/-- The odd prism has a positive lower bound on the gap at each nonnegative column price. -/
theorem square_error_bound {d k : ℕ} {m : Finset (V I × V I) → ℝ}
    (h : SubtourSOS d m) (hk : Fintype.card I = 2*k+1)
    (hk1 : 1 ≤ k) (hd : 1 ≤ d) (hdeg : k+1 ≤ 2*(d+1))
    {P : ℝ} (hP : 0 ≤ P) :
    let C := errorPrice k (topEdges (I := I)).card
    let a := 2+2*P
    4 * (Fintype.card I : ℝ) + 2 * P * Fintype.card I + a / (a + 4*C^2) ≤
      objective (PairCyclePrice.cost (OddPrice.columns (I := I)) P) (fun u v => m {(u,v)}) := by
  intro C a
  let A := vertGapSum (baseProj m)
  let D := diagSum (baseProj m)
  have hA : 0 ≤ A := vertGapSum_nonneg _ h.signed.base
  have hD : 0 ≤ D := sum_nonneg fun _ _ => sum_nonneg fun _ _ => h.signed.base.nonneg_x _ _
  have ha : 0 < a := by dsimp [a]; linarith
  have hcount : expectedCount (topEdges (I := I)) m ≤ (k : ℝ) + C * Real.sqrt A := by
    apply count_le_of_conflict_error h.psd h.norm (by omega) hdeg hk1
    intro B hB
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hB
    obtain ⟨e,he,f,hf,hne,hc⟩ := exists_conflicting hk hsub hcard
    exact ⟨e,he,f,hf,hne,conflicting_moment_le h hd (hsub he) (hsub hf) hne hc⟩
  have hrel : 2 * expectedCount (topEdges (I := I)) m + D =
      (Fintype.card I : ℝ) + A := two_top_sum_add_diagSum_general h
  have hn : (Fintype.card I : ℝ) = 2*(k : ℝ)+1 := by exact_mod_cast hk
  have hgap := gap_algebra (C := C) hA hD ha (by linarith only [hcount,hrel,hn,hA])
  rw [PairCyclePrice.objective_cost _ _ h.signed.base.symm,PrismRank.price_identity h.signed,
    column_penalty_eq h.signed.projection]
  rw [show (fun u v => m {(u,v)}) = baseProj m from rfl]
  dsimp only [a,A,D] at hgap ⊢
  linarith only [hgap]

#print axioms square_error_bound
end PrismSquares
