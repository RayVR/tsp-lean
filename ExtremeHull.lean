import TripleCounts
import Mathlib.Analysis.Convex.KreinMilman

/-!
# Extreme points of the triple polytope

The feasible set is compact and convex. The edge map is linear.
Thus a test on extreme points suffices for the full tour hull inclusion.
-/

namespace FractionalCuts
open Finset TourHull
noncomputable section

variable {V : Type} [Fintype V]

theorem compact_tripleWeights :
    IsCompact {U : V → V → V → ℝ | TripleWeights U} := by
  have hclosed : IsClosed {U : V → V → V → ℝ | TripleWeights U} := by
    have heq : {U : V → V → V → ℝ | TripleWeights U} =
        {U | (∀ i j l, 0 ≤ U i j l) ∧ (∀ i j l, U i j l = U i l j) ∧
          (∀ i j l, U i j l = U j i l) ∧ (∀ i j, U i j j = 0) ∧
          (∀ i, ∑ j, ∑ l, U i j l = 2) ∧
          (∀ S : Finset V, ∀ _ : 2 ≤ S.card, ∀ _ : S ≠ univ,
            (∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, U i j l) ≤ 2 * ((S.card : ℝ)-2))} := by
      ext U
      exact ⟨fun h => ⟨h.nonneg,h.arms,h.centers,h.diag,h.degree,h.sparse⟩,
        fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩⟩
    rw [heq]
    simp only [Set.setOf_and,Set.setOf_forall]
    repeat' first
      | apply IsClosed.inter
      | apply isClosed_iInter; intro x
      | apply isClosed_le
      | apply isClosed_eq
    all_goals fun_prop
  apply (isCompact_Icc (a := (0 : V → V → V → ℝ)) (b := fun _ _ _ => 2)).of_isClosed_subset
    hclosed
  intro U hu
  change TripleWeights U at hu
  refine ⟨hu.nonneg,fun i j l => ?_⟩
  have hrow (a : V) : 0 ≤ ∑ b, U i a b := sum_nonneg fun b _ => hu.nonneg i a b
  exact (single_le_sum (f := U i j) (fun b _ => hu.nonneg i j b) (mem_univ l)).trans
    ((single_le_sum (f := fun a => ∑ b, U i a b) (fun a _ => hrow a)
      (mem_univ j)).trans_eq (hu.degree i))

theorem convex_tripleWeights :
    Convex ℝ {U : V → V → V → ℝ | TripleWeights U} := by
  intro U hu T ht a b ha hb hab
  change TripleWeights U at hu
  change TripleWeights T at ht
  refine ⟨fun i j l => add_nonneg (mul_nonneg ha (hu.nonneg i j l))
    (mul_nonneg hb (ht.nonneg i j l)),?_,?_,?_,?_,?_⟩
  · intro i j l
    simp only [Pi.add_apply,Pi.smul_apply,hu.arms i j l,ht.arms i j l]
  · intro i j l
    simp only [Pi.add_apply,Pi.smul_apply,hu.centers i j l,ht.centers i j l]
  · intro i j
    simp [hu.diag,ht.diag]
  · intro i
    have h1 : ∑ j, ∑ l, U i j l = 2 := hu.degree i
    have h2 : ∑ j, ∑ l, T i j l = 2 := ht.degree i
    simp only [used,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,h1,h2]
    linarith
  intro S hs hS
  have hu' := mul_le_mul_of_nonneg_left (hu.sparse S hs hS) ha
  have ht' := mul_le_mul_of_nonneg_left (ht.sparse S hs hS) hb
  unfold tripleMass at *
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum]
  exact (add_le_add hu' ht').trans_eq (by rw [← add_mul,hab,one_mul])

/-- It suffices to test the extreme points before the edge projection. -/
theorem extreme_triples_suffice [DecidableEq V] (r : V)
    (h : ∀ U ∈ Set.extremePoints ℝ {W : V → V → V → ℝ | TripleWeights W},
      used U ∈ convexHull ℝ (points r)) :
    ∀ U, TripleWeights U → used U ∈ convexHull ℝ (points r) := by
  let f : (V → V → V → ℝ) →ₗ[ℝ] (V → V → ℝ) :=
    { toFun := used
      map_add' := by
        intro U T
        ext i j
        simp [used,sum_add_distrib]
      map_smul' := by
        intro a U
        ext i j
        simp [used,mul_sum] }
  have hc := ((points_finite r).isCompact_convexHull.isClosed).preimage
    f.continuous_of_finiteDimensional
  have hv := (convex_convexHull ℝ (points r)).linear_preimage f
  have hi := closure_minimal (convexHull_min (fun U hu => h U hu) hv) hc
  rw [closure_convexHull_extremePoints compact_tripleWeights convex_tripleWeights] at hi
  exact fun _ hu => hi hu

#print axioms extreme_triples_suffice
end
end FractionalCuts
