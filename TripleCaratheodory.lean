import ExtremeDenominator
import ExtremeHull
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Finite representations of triple tensors

Each feasible triple tensor is a short convex combination of extreme tensors.
-/

namespace FractionalCuts
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private abbrev Tensor (V : Type) := V → V → V → ℝ

/-- A finite integer grid contains each extreme tensor after multiplication by a positive integer. -/
theorem finite_extreme_tripleWeights :
    (Set.extremePoints ℝ {U : Tensor V | TripleWeights U}).Finite := by
  let N := (Fintype.card V ^ 3).factorial
  let X := Fin (N+1) × (V → V → V → Fin (6*N+1))
  let f := fun x : X => fun i j l => ((x.2 i j l).val : ℝ) / (3 * x.1.val)
  apply (Set.finite_range f).subset
  intro U hu
  obtain ⟨q,hq,hb,ht⟩ := extreme_tripleWeights_denominator hu
  choose m hm using ht
  have hc := hu.1.counts hq hm
  have hm' (i j l : V) : m i j l < 6*N+1 := by
    have hs : m i j l ≤ ∑ b, m i j b :=
      single_le_sum (f := m i j) (fun _ _ => Nat.zero_le _) (mem_univ l)
    have ha : (∑ b, m i j b) ≤ ∑ a, ∑ b, m i a b :=
      single_le_sum (f := fun a => ∑ b, m i a b) (fun _ _ => Nat.zero_le _) (mem_univ j)
    rw [hc.degree] at ha
    change q ≤ N at hb
    omega
  refine ⟨(⟨q,Nat.lt_succ_of_le hb⟩,fun i j l => ⟨m i j l,hm' i j l⟩),?_⟩
  funext i j l
  change (m i j l : ℝ) / (3 * q) = U i j l
  rw [← hm]
  field_simp

omit [DecidableEq V] in
private theorem ambient_finrank :
    Module.finrank ℝ (Tensor V) = Fintype.card V ^ 3 := by
  simp only [Tensor, Module.finrank_pi_fintype, Module.finrank_pi]
  simp [pow_succ, mul_assoc]

/-- Each feasible triple tensor is a convex combination of at most `n³ + 1` extreme tensors. -/
theorem tripleWeights_caratheodory {U : Tensor V} (hU : TripleWeights U) :
    ∃ T : Finset (Tensor V),
      T.card ≤ Fintype.card V ^ 3 + 1 ∧
      (∀ W ∈ T, W ∈ Set.extremePoints ℝ {Z : Tensor V | TripleWeights Z}) ∧
      ∃ w : Tensor V → ℝ,
        (∀ W ∈ T, 0 ≤ w W) ∧
        ∑ W ∈ T, w W = 1 ∧
        ∀ i j l, ∑ W ∈ T, w W * W i j l = U i j l := by
  let K : Set (Tensor V) := {W | TripleWeights W}
  let E : Set (Tensor V) := Set.extremePoints ℝ K
  have hfinite : E.Finite := finite_extreme_tripleWeights
  have hclosed : IsClosed (convexHull ℝ E) := hfinite.isCompact_convexHull.isClosed
  have hKM := closure_convexHull_extremePoints
    (s := K) (compact_tripleWeights (V := V)) (convex_tripleWeights (V := V))
  have hclosure : closure (convexHull ℝ E) = convexHull ℝ E := hclosed.closure_eq
  have hconv : U ∈ convexHull ℝ E := by
    rw [← hclosure, hKM]
    exact hU
  rw [convexHull_eq_union] at hconv
  simp only [Set.mem_iUnion, exists_prop] at hconv
  obtain ⟨T, hTE, hTI, hUT⟩ := hconv
  have hcard : T.card ≤ Fintype.card V ^ 3 + 1 := by
    have hAI := hTI.card_le_finrank_succ
    have hspan := Submodule.finrank_le (vectorSpan ℝ (Set.range ((↑) : T → Tensor V)))
    rw [ambient_finrank] at hspan
    simpa only [Fintype.card_coe] using hAI.trans (Nat.add_le_add_right hspan 1)
  obtain ⟨w, hw, hsum, hcenter⟩ := Finset.mem_convexHull'.mp hUT
  refine ⟨T, hcard, fun W hW => hTE hW, w, hw, hsum, ?_⟩
  intro i j l
  have h := congrFun (congrFun (congrFun hcenter i) j) l
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h

#print axioms finite_extreme_tripleWeights
#print axioms tripleWeights_caratheodory
end
end FractionalCuts
