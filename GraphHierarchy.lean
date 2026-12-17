import SquareRelabel
import SquaresImplySA
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
The unit cost of each graph edge and the degree equations give a lower bound of one for each city.
An ordered square witness that attains this bound also gives exact unordered optima.
-/

namespace GraphHierarchy
open Finset StandardSA

variable {V W : Type} [Fintype V] [LinearOrder V] [Fintype W] [DecidableEq W]
  {d t r : ℕ}

/-- Each fractional solution costs a minimum of one for each city. -/
theorem lower (c : V → V → ℝ) (hc : ∀ u v, u ≠ v → 1 ≤ c u v)
    {y : Finset (Edge V) → ℝ} (hy : Feasible t y) :
    (Fintype.card V : ℝ) ≤ objective c (projection y) := by
  let x := fun u v => SALifting.orderedMoment y {(u,v)}
  have hx : FractionalCuts.SubtourFeasible x := (SALifting.to_signed hy).projection
  rw [← SALifting.objective_orderedMoment]
  change _ ≤ FractionalCuts.objective c x
  unfold FractionalCuts.objective
  have hr (u : V) : 2 ≤ ∑ v, c u v * x u v := by
    rw [← hx.row_sum u]
    refine sum_le_sum fun v _ => ?_
    by_cases h : u = v
    · subst v
      rw [hx.diag_zero,mul_zero]
    exact le_mul_of_one_le_left (hx.nonneg _ _) (hc _ _ h)
  have h := sum_le_sum (s := univ) fun u _ => hr u
  rw [sum_const,card_univ,nsmul_eq_mul] at h
  linarith

/-- One witness gives exact optima at all smaller orders on the same graph. -/
theorem exact_of_squares (hd : 1 ≤ d) (e : V ≃ W) {m : Finset (W × W) → ℝ}
    (hm : SubtourSquares.SubtourSOS d m) (c : W → W → ℝ)
    (hv : FractionalCuts.objective c (fun u v => m {(u,v)}) = Fintype.card W)
    (G : SimpleGraph V) (hg : G.Connected)
    (hc : ∀ u v, (G.dist u v : ℝ) = c (e u) (e v)) :
    let cost := fun u v => (G.dist u v : ℝ)
    (∀ r, 1 ≤ r → r ≤ d+1 →
      IsLeast {b : ℝ | ∃ y, StandardSOS.Feasible r y ∧ objective cost (projection y) = b}
        (Fintype.card V : ℝ)) ∧
    (∀ t, t ≤ d →
      IsLeast {b : ℝ | ∃ y, Feasible t y ∧ objective cost (projection y) = b}
        (Fintype.card V : ℝ)) := by
  intro cost
  have h1 (u v : V) (h : u ≠ v) : 1 ≤ cost u v :=
    by
      dsimp only [cost]
      exact_mod_cast (show 1 ≤ G.dist u v from hg.pos_dist_of_ne h)
  have hM := SquareRelabel.subtourSOS_comap e hm
  have hval : objective cost (fun u v => SAPrismGauge.pullMoment e m {(u,v)}) =
      (Fintype.card V : ℝ) := by
    have h := SquareRelabel.objective_comap_gauge e hm c cost (fun _ => 0)
      (fun u v _ => by simp [cost,hc])
    rw [hv,← Fintype.card_congr e,sum_const_zero,mul_zero,add_zero] at h
    exact h
  have hsos (r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ d+1) :
      IsLeast {b : ℝ | ∃ y, StandardSOS.Feasible r y ∧ objective cost (projection y) = b}
        (Fintype.card V : ℝ) := by
    refine ⟨⟨_,StandardSOS.of_subtourSOS hd hr hr' hM,?_⟩,?_⟩
    · rw [StandardSOS.objective_ofOrdered hr hM,hval]
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨z,hz,hp⟩ := StandardSOS.exists_sa hr hy
    rw [← hp]
    exact lower cost h1 hz
  refine ⟨hsos,?_⟩
  intro t ht
  obtain ⟨y,hy,hyv⟩ := (hsos (t+1) (by omega) (by omega)).1
  obtain ⟨z,hz,hp⟩ := StandardSOS.exists_sa (by omega : 1 ≤ t+1) hy
  refine ⟨⟨z,hz,by rw [hp,hyv]⟩,?_⟩
  rintro _ ⟨w,hw,rfl⟩
  exact lower cost h1 hw

#print axioms lower
#print axioms exact_of_squares

end GraphHierarchy
