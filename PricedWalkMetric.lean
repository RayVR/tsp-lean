import WalkLowerMetric
import CutObjectives
import SupportClosure

/-!
# Priced metrics from even walks

Each support edge costs the sum of its vertex potentials.
The same sum is a lower bound for each pair of distinct vertices.
-/

namespace RailBridge.Paired

open Finset FractionalCuts CutObjectives TSPRealTours

noncomputable section

variable {V D : Type} [Fintype V] [DecidableEq V]
    [Fintype D] [DecidableEq D]

/-- Nonnegative vertex prices give an optimal metric and a dominated even walk for each tour. -/
theorem priced_walk_metric (g : D → V × V) (hloop : ∀ e, (g e).1 ≠ (g e).2)
    (hall : Connected g univ) (hx : SubtourFeasible (graphPoint 4 g))
    (r : V) (p : V → ℝ) (hp : ∀ u, 0 ≤ p u) :
    ∃ c : V → V → ℝ,
      (∀ u v, c u v = c v u) ∧
      (∀ u, c u u = 0) ∧
      (∀ u v, 0 ≤ c u v) ∧
      (∀ u v z, c u z ≤ c u v + c v z) ∧
      (∀ u v, u ≠ v → p u + p v ≤ c u v) ∧
      (∀ e, c (g e).1 (g e).2 = p (g e).1 + p (g e).2) ∧
      objective c (graphPoint 4 g) = 2 * ∑ v, p v ∧
      (∀ z, SubtourFeasible z → objective c (graphPoint 4 g) ≤ objective c z) ∧
      ∀ l, IsTour r l → ∃ x : D → ℕ,
        Connected g (univ.filter fun e => 0 < x e) ∧
        (∀ v, Even (∑ e ∈ star g v, x e)) ∧
        (∑ e, (x e : ℝ) * (p (g e).1 + p (g e).2)) ≤ pathCost c r l r := by
  let w : D → ℝ := fun e => p (g e).1 + p (g e).2
  have hw (e : D) : 0 ≤ w e := add_nonneg (hp _) (hp _)
  obtain ⟨m,hm_symm,hm_diag,hm_nonneg,hm_tri,hm_edge,hm_walk⟩ :=
    walk_metric g hloop hall r w hw
  let d : V → V → ℝ := fun u v => if u = v then 0 else p u + p v
  have hd_symm (u v : V) : d u v = d v u := by
    by_cases huv : u = v
    · subst v
      simp [d]
    · simp [d,huv,Ne.symm huv,add_comm]
  have hd_diag (u : V) : d u u = 0 := by simp [d]
  have hd_nonneg (u v : V) : 0 ≤ d u v := by
    by_cases huv : u = v
    · simp [d,huv]
    · simp only [d,if_neg huv]
      exact add_nonneg (hp u) (hp v)
  have hd_tri (u v z : V) : d u z ≤ d u v + d v z := by
    by_cases huz : u = z
    · subst z
      by_cases huv : u = v
      · subst v
        simp [d]
      · have hvu : v ≠ u := Ne.symm huv
        simp only [d,if_pos rfl,if_neg huv,if_neg hvu]
        linarith [hp u,hp v]
    · by_cases huv : u = v
      · subst v
        simp [d]
      · by_cases hvz : v = z
        · subst z
          simp [d]
        · simp only [d,if_neg huz,if_neg huv,if_neg hvz]
          linarith [hp v]
  let c : V → V → ℝ := fun u v => max (d u v) (m u v)
  have hc_symm (u v : V) : c u v = c v u := by
    simp only [c,hd_symm u v,hm_symm u v]
  have hc_diag (u : V) : c u u = 0 := by
    simp only [c,hd_diag u,hm_diag u,max_self]
  have hc_nonneg (u v : V) : 0 ≤ c u v :=
    le_max_of_le_left (hd_nonneg u v)
  have hc_tri (u v z : V) : c u z ≤ c u v + c v z := by
    refine max_le ?_ ?_
    · exact (hd_tri u v z).trans
        (add_le_add (le_max_left _ _) (le_max_left _ _))
    · exact (hm_tri u v z).trans
        (add_le_add (le_max_right _ _) (le_max_right _ _))
  have hc_lower (u v : V) (huv : u ≠ v) : p u + p v ≤ c u v := by
    calc
      p u + p v = d u v := by simp [d,huv]
      _ ≤ c u v := le_max_left _ _
  have hc_edge (e : D) : c (g e).1 (g e).2 = p (g e).1 + p (g e).2 := by
    have hd : d (g e).1 (g e).2 = w e := by simp [d,w,hloop e]
    have hm : m (g e).1 (g e).2 ≤ w e := hm_edge e
    simp only [c,hd]
    exact max_eq_left hm
  have hd_objective (z : V → V → ℝ) (hz : SubtourFeasible z) :
      objective d z = 2 * ∑ v, p v := by
    rw [← objective_potential hz.symm hz.row_sum p]
    unfold objective
    congr 1
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    by_cases huv : u = v
    · subst v
      simp [d,hz.diag_zero]
    · simp [d,huv]
  have hc_objective : objective c (graphPoint 4 g) = 2 * ∑ v, p v := by
    rw [graphPoint_cost 4 g c hc_symm]
    calc
      2 / (4 : ℝ) * ∑ e, c (g e).1 (g e).2 =
          2 / (4 : ℝ) * ∑ e, (p (g e).1 + p (g e).2) := by
            congr 1
            exact sum_congr rfl fun e _ => hc_edge e
      _ = objective d (graphPoint 4 g) := by
            rw [graphPoint_cost 4 g d hd_symm]
            congr 1
            exact sum_congr rfl fun e _ => by simp [d,hloop e]
      _ = 2 * ∑ v, p v := hd_objective _ hx
  have hc_optimal (z : V → V → ℝ) (hz : SubtourFeasible z) :
      objective c (graphPoint 4 g) ≤ objective c z := by
    rw [hc_objective,← hd_objective z hz]
    exact HalfCuts.objective_mono hz fun u v => le_max_left _ _
  refine ⟨c,hc_symm,hc_diag,hc_nonneg,hc_tri,hc_lower,hc_edge,hc_objective,
    hc_optimal,fun l hl => ?_⟩
  obtain ⟨x,hconn,heven,hcost⟩ := hm_walk l hl
  refine ⟨x,hconn,heven,?_⟩
  exact hcost.trans (pathCost_mono m c (fun u v => le_max_right _ _) r l r)

#print axioms priced_walk_metric

end
end RailBridge.Paired
