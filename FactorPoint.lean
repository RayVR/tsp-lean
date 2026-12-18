import FactorBlossomCut
import FactorBlossom

/-!
# A perfect matching point from the half-integral cuts

If a cut separates two slots of one vertex, its incident edges give the bound.
For all other cuts, apply the blossom inequality for the separated ports.
-/

namespace FactorGadget
open Finset FractionalCuts OddMatching
noncomputable section

theorem lift_point {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}
    (hx : HalfCuts.Feasible x) (hn : 4 ≤ Fintype.card V) : Point (lift x) := by
  have h1 (a b : V) : x a b ≤ 1 := by
    by_cases hab : a = b
    · subst b
      simp [hx.1.diag_zero]
    have hpair : ({a,b} : Finset V) ≠ univ := by
      intro e
      have h := congrArg Finset.card e
      simp [hab] at h
      omega
    have h := hx.1.subtour {a,b} (by simp) hpair
    rw [TourMoments.cut_pair hx.1 hab] at h
    linarith
  obtain ⟨hs,hz,hp,hr⟩ := lift_point_fields hx.1 h1
  refine ⟨hs,hz,hp,hr,fun S ho => ?_⟩
  by_cases he : ∀ a, slot0 a ∈ S ↔ slot1 a ∈ S
  · exact (half_blossom hx hn S (defects_odd S ho he) _).trans (blossom_cut_le hx.1 S he)
  exact (not_forall.mp he).elim fun a ha => slots_cut hx.1 h1 S a ha

#print axioms lift_point
end
end FactorGadget
