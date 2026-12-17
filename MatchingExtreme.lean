import OddMatching
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation

/-!
# Reduction to extreme points of the odd cut relaxation

The set of perfect matching matrices is finite. Its convex hull is closed.
A decomposition of the extreme points thus gives a decomposition of each point.
-/

namespace OddMatching
open Finset FractionalCuts
noncomputable section

variable {V : Type} [Fintype V]

theorem mixture_iff {x : V → V → ℝ} :
    Mixture x ↔ x ∈ convexHull ℝ {M | Atom M} := by
  rw [mem_convexHull_iff_exists_fintype]
  constructor
  · rintro ⟨I,fi,p,M,hp,hs,ha,he⟩
    refine ⟨I,fi,p,M,hp,hs,ha,?_⟩
    funext a b
    simpa only [sum_apply,Pi.smul_apply,smul_eq_mul] using he a b
  · rintro ⟨I,fi,p,M,hp,hs,ha,he⟩
    refine ⟨I,fi,p,M,hp,hs,ha,fun a b => ?_⟩
    rw [← he]
    simp only [sum_apply,Pi.smul_apply,smul_eq_mul]

theorem Atom.mixture {x : V → V → ℝ} (hx : Atom x) : Mixture x :=
  mixture_iff.mpr (subset_convexHull ℝ _ hx)

variable [DecidableEq V]

private theorem compact_point : IsCompact {x : V → V → ℝ | Point x} := by
  have hbox : IsCompact {x : V → V → ℝ | ∀ i j, x i j ∈ Set.Icc (0:ℝ) 2} :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_Icc
  apply hbox.of_isClosed_subset
  · have heq : {x : V → V → ℝ | Point x} =
        {x | (∀ i j, x i j = x j i) ∧ (∀ i, x i i = 0) ∧ (∀ i j, 0 ≤ x i j) ∧
          (∀ i, ∑ j, x i j = 2) ∧ (∀ S : Finset V, Odd S.card → 2 ≤ cutWeight x S)} := by
      ext x
      exact ⟨fun h => ⟨h.symm,h.diag,h.nonneg,h.row,h.odd⟩,
        fun ⟨h1,h2,h3,h4,h5⟩ => ⟨h1,h2,h3,h4,h5⟩⟩
    rw [heq]
    simp only [Set.setOf_and,Set.setOf_forall]
    repeat' first | apply IsClosed.inter | apply isClosed_iInter; intro
    all_goals first | apply isClosed_eq | apply isClosed_le
    all_goals try unfold cutWeight crossWeight
    all_goals fun_prop
  · intro x hx i j
    have h : Point x := hx
    exact ⟨h.nonneg i j,(single_le_sum (fun a _ => h.nonneg i a) (mem_univ j)).trans_eq
      (h.row i)⟩

theorem convex_point : Convex ℝ {x : V → V → ℝ | Point x} := by
  intro x hx y hy a b ha hb hab
  change Point x at hx
  change Point y at hy
  change Point (a • x + b • y)
  constructor
  · intro i j
    simp [hx.symm i j,hy.symm i j]
  · intro i
    simp [hx.diag,hy.diag]
  · intro i j
    exact add_nonneg (mul_nonneg ha (hx.nonneg _ _)) (mul_nonneg hb (hy.nonneg _ _))
  · intro i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,
      hx.row,hy.row]
    linarith
  · intro S hs
    have he : cutWeight (a • x + b • y) S = a * cutWeight x S + b * cutWeight y S := by
      simp only [cutWeight,crossWeight,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
        sum_add_distrib,← mul_sum]
    rw [he]
    linarith [mul_le_mul_of_nonneg_left (hx.odd S hs) ha,
      mul_le_mul_of_nonneg_left (hy.odd S hs) hb]

theorem mixture_of_extreme
    (h : ∀ x ∈ Set.extremePoints ℝ {z : V → V → ℝ | Point z}, Mixture x)
    {x : V → V → ℝ} (hx : Point x) : Mixture x := by
  have hf : {x : V → V → ℝ | ∀ i j, x i j ∈ ({0,2} : Set ℝ)}.Finite :=
    Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.toFinite _
  have hfin : {M : V → V → ℝ | Atom M}.Finite := hf.subset fun M hm i j => by
    have ht : Atom M := hm
    simpa using ht.entries i j
  have hsub : Set.extremePoints ℝ {z : V → V → ℝ | Point z} ⊆
      convexHull ℝ {M | Atom M} := fun z hz => mixture_iff.mp (h z hz)
  have hh := closure_minimal (convexHull_min hsub (convex_convexHull _ _))
    hfin.isCompact_convexHull.isClosed
  rw [closure_convexHull_extremePoints compact_point convex_point] at hh
  exact mixture_iff.mpr (hh hx)

#print axioms mixture_of_extreme
end
end OddMatching
