import OddPrice
import NullMoments
import SquareProjection
import PrismUpper

namespace PrismSquares

open Finset FractionalCuts LiftedSubtour SubtourSquares PrismForest PrismPrice

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- At the fractional optimum, each vertical edge has weight one and each diagonal has weight zero. -/
theorem optimal_edges {d : ℕ} {m : Finset (V I × V I) → ℝ}
    (h : Signed d m)
    (hle : objective CombGap.cost (fun i j => m {(i,j)}) ≤ 4 * (Fintype.card I : ℝ)) :
    (∀ i : I, m {((i,true),(i,false))} = 1) ∧
      ∀ i j : I, j ≠ i → m {((i,true),(j,false))} = 0 := by
  rw [PrismRank.price_identity h] at hle
  have hv := vertGapSum_nonneg (baseProj m) h.base
  have hdiag (i : I) : 0 ≤ ∑ j ∈ univ.erase i, baseProj m (i,true) (j,false) :=
    sum_nonneg fun _ _ => h.base.nonneg_x _ _
  have hD : 0 ≤ diagSum (baseProj m) := sum_nonneg fun i _ => hdiag i
  have hv0 : vertGapSum (baseProj m) = 0 := by linarith
  have hd0 : diagSum (baseProj m) = 0 := by linarith
  constructor
  · intro i
    unfold vertGapSum at hv0
    exact (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
      (fun j _ => sub_nonneg.mpr (h.base.le_q (j,true) (j,false)))).mp hv0 i (mem_univ _))).symm
  · intro i j hne
    unfold diagSum at hd0
    have hi := (sum_eq_zero_iff_of_nonneg (fun u _ => hdiag u)).mp hd0 i (mem_univ _)
    exact (sum_eq_zero_iff_of_nonneg
      (fun v _ => h.base.nonneg_x (i,true) (v,false))).mp hi j (mem_erase.mpr ⟨hne,mem_univ _⟩)

/-- Odd matching on one row rules out the fractional optimum at moment order `d+1`. -/
theorem squares_strict {k d : ℕ} (hk : Fintype.card I = 2*k+1) (hk1 : 1 ≤ k)
    (hd : k ≤ 2*d) {m : Finset (V I × V I) → ℝ} (h : SubtourSOS d m) :
    4 * (Fintype.card I : ℝ) < objective CombGap.cost (fun i j => m {(i,j)}) := by
  by_contra! hle
  obtain ⟨hv,hz⟩ := optimal_edges h.signed hle
  let lift : I × I → V I × V I := fun e => ((e.1,true),(e.2,true))
  let top (S : Finset (I × I)) := m (S.image lift)
  have hpsd : Localizing.PSD (d+1) top := by
    intro T _ S y hS
    simpa only [top,image_union] using h.psd T (fun i => (S i).image lift) y
      (fun i => card_image_le.trans (hS i))
  apply OddConditioning.odd_psd_infeasible hk hk1 (by omega) (by omega)
    (m := top) (by simp [top,h.norm]) hpsd
  · intro S hS u v
    have hT : (S.image lift).card ≤ 2*d := card_image_le.trans (by omega : S.card ≤ 2*d)
    simpa [top,lift] using h.symm _ hT (u,true) (v,true)
  · intro S hS u
    have hT : (S.image lift).card ≤ 2*d := card_image_le.trans (hS.trans hd)
    simpa [top,lift] using h.diag _ hT (u,true)
  · intro S hS u
    let T := S.image lift
    have hT : T.card ≤ 2*d := card_image_le.trans (hS.trans hd)
    have hv' := h.psd.mandatory ((hv u).trans h.norm.symm) T hT
    have hz' (v : I) (hne : v ≠ u) := h.psd.forbidden (hz u v hne) T hT
    simpa [top,lift,T] using PrismUpper.horizontal_sum m T u hv' hz' (h.row_sum T hT (u,true))

/-- The strict lower bound also holds with nonnegative column prices. -/
theorem priced_strict {k d : ℕ} (hk : Fintype.card I = 2*k+1) (hk1 : 1 ≤ k)
    (hd : k ≤ 2*d) {P : ℝ} (hP : 0 ≤ P)
    {m : Finset (V I × V I) → ℝ} (h : SubtourSOS d m) :
    4 * (Fintype.card I : ℝ) + 2 * P * Fintype.card I <
      objective (PairCyclePrice.cost (OddPrice.columns (I := I)) P) (fun i j => m {(i,j)}) := by
  rw [PairCyclePrice.objective_cost _ _ h.signed.base.symm]
  have hp := mul_le_mul_of_nonneg_left (OddPrice.penalty_lower (by omega) h.signed) hP
  have hs := squares_strict hk hk1 hd h
  linarith

#print axioms optimal_edges
#print axioms squares_strict
#print axioms priced_strict
end PrismSquares
