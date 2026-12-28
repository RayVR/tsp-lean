import SquareSwitch.Price
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.Convex.Topology

/-!
# The polytope of switches that give a single cycle

Each variable gives the probability of the second matching on one square.
Partitions of all initial rows give an exact description of the polytope.
-/

namespace RailBridge.SquareSwitch
open Finset
noncomputable section

open Uniform Paired FactorSwap
open scoped symmDiff

variable {V E I : Type} [Fintype E] [DecidableEq E] [DecidableEq V] [DecidableEq I]
    {g : E → V × V}

namespace Switches
variable {s : Switches g I} {A B : Finset I} {i : I} {e : E}

def choices (s : Switches g I) : Set (I → ℝ) :=
  Set.range fun B : {B : Finset I // Connected g (s.row B)} => bitVec B.val

variable [Fintype V]

private theorem convex_pay (s : Switches g I) :
    Convex ℝ {x | (∀ i, x i ∈ Set.Icc (0:ℝ) 1) ∧ s.Pay x} := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro i
    exact convex_Icc (0:ℝ) 1 (hx.1 i) (hy.1 i) ha hb hab
  intro A f hf
  have he (i) : changeProb A (a • x + b • y) i =
      a * changeProb A x i + b * changeProb A y i := by
    simp only [changeProb,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    split <;> linarith
  simp_rw [he]
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have hu := add_le_add (mul_le_mul_of_nonneg_left (hx.2 A f hf) ha)
    (mul_le_mul_of_nonneg_left (hy.2 A f hf) hb)
  rwa [← add_mul,hab,one_mul] at hu

private theorem pay_one (hg : Quartic g) (hq : ∀ i, s.Square i)
    (hc : Connected g (s.row B)) : s.Pay (bitVec B) := by
  intro A f hf
  have he (i) : changeProb A (bitVec B) i = if i ∈ A ∆ B then (1:ℝ) else 0 := by
    by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [mem_symmDiff,bitVec,changeProb,ha,hb]
  simp_rw [he]
  rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast required hg hq hf hc

variable [Fintype I] [Nonempty V] {x : I → ℝ}

/-- The partition inequalities are necessary and sufficient for the
prescribed switch probabilities. -/
theorem switch_hull (hg : Quartic g) (hq : ∀ i, s.Square i) :
    x ∈ convexHull ℝ s.choices ↔ (∀ i, x i ∈ Set.Icc (0:ℝ) 1) ∧ s.Pay x := by
  classical
  constructor
  · intro h
    refine convexHull_min ?_ (convex_pay s) h
    rintro y ⟨B,rfl⟩
    refine ⟨?_,pay_one hg hq B.property⟩
    intro i
    simp only [bitVec,Set.mem_Icc]
    split <;> norm_num
  rintro ⟨hx,hp⟩
  by_contra hn
  have hfin : s.choices.Finite := Set.finite_range _
  obtain ⟨L,b,hb,hsep⟩ := geometric_hahn_banach_point_closed (convex_convexHull _ _)
    hfin.isCompact_convexHull.isClosed hn
  let d (i j : I) := if i = j then (1:ℝ) else 0
  have he (y : I → ℝ) : (∑ i, y i * L (d i)) = L y := by
    have hy : ∑ i, y i • d i = y := by
      ext j
      simp [sum_apply,d]
    conv_rhs => rw [← hy]
    simp only [map_sum,map_smul,smul_eq_mul]
  obtain ⟨B,hB,hc⟩ := signed hg hq hp hx (fun i => L (d i))
  rw [he,he] at hc
  have hm : bitVec B ∈ s.choices := ⟨⟨B,hB⟩,rfl⟩
  exact (not_le_of_gt (hb.trans (hsep _ (subset_convexHull ℝ _ hm)))) hc

#print axioms switch_hull

end Switches

end
end RailBridge.SquareSwitch
