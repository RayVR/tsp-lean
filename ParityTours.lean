import OrderDegree
import ParityGap
import StepAllowed
import TripleTour
import CellDirection

/-!
# From parity equations to a linear gap in tour cost

Each integral tour gives an assignment. Each expensive tour edge can cover at most
32 incorrect equations. The Boolean moment functional gives zero mass to all expensive edges.
-/

namespace XorTour
open XorExpansion XorCharacters OrderedCycle TripleMetric TSPRealTours Finset
noncomputable section

variable {n d r : ℕ} {P : Ports n} {b : Eqn n → Bool}

theorem city_card (n : ℕ) : Fintype.card (City (Node n)) = 10443 * n := by
  rw [Fintype.card_prod,node_card,Fintype.card_fin]
  ring

variable [NeZero n]

theorem city_size : 3 ≤ Fintype.card (City (Node n)) := by
  rw [city_card]
  have := NeZero.pos n
  omega

/-- The number of incorrect equations divided by 32 bounds the tour penalty from below. -/
theorem tour_penalty
    (hb : ∀ ω, n ≤ (univ.filter fun i => parity P ω i ≠ b i).card)
    {a : City (Node n)} {l : List (City (Node n))} (ht : IsTour a l) :
    (Fintype.card (City (Node n)) : ℝ) + n / 32 ≤ pathCost (cost (Arc P b)) a l a := by
  obtain ⟨D,R,hd,ha,ho,hi,hne⟩ := tour_reduction _ (arc_loopless P b) node_size ht
  have h : (n : ℝ) ≤ 16 * D.card := by
    exact_mod_cast (hb _).trans (violation_count ha ho hi hne)
  linarith

/-- The number of input bits for a path test is independent of the tour length. -/
theorem path_moments [LinearOrder (City (Node n))]
    (P : Ports n) (b : Eqn n → Bool) (μ : ((Var n → Bool) → ℝ) →ₗ[ℝ] ℝ)
    (hn : μ 1 = 1) (hpos : ∀ z ∈ degreeSpace d, 0 ≤ μ (z^2))
    (hr : 1 ≤ r) (hd : 15 * r ≤ d) :
    StandardSOS.Feasible r
      (PathSplitLift.moments r μ (x (fun ω => tripleKey (key P b ω)))) := by
  have h := local_triple P b
  exact OrderedCycle.feasible city_size _ (fun ω => tripleKey_injective (key_inj P b ω))
    r 15 hr degreeSystem μ hn (fun z hz => hpos z (degreeSpace_mono hd hz))
    (fun u v => degreeSpace_mono (by decide : 5 ≤ 15) (h.arc u v))
    (fun a c _ u v => h.path a c u v)

variable {μ : ((Var n → Bool) → ℝ) →ₗ[ℝ] ℝ}
variable (hz : ∀ (i : Eqn n) (f : (Var n → Bool) → ℝ), f ∈ degreeSpace d →
  (∀ ω, f ω = 0 ∨ f ω = 1) → (∀ ω, parity P ω i = b i → f ω = 0) → μ f = 0)
include hz

private theorem arc_zero (hd : 5 ≤ d) (u v : City (Node n)) (h : ¬ unit (Arc P b) u v) :
    μ (x (fun ω => tripleKey (key P b ω)) u v) = 0 := by
  obtain ⟨i,hi⟩ := step_allowed P b u.1
  apply hz i _ (degreeSpace_mono hd ((local_triple P b).arc u v))
  · intro ω
    unfold x
    split <;> simp
  intro ω hω
  unfold x
  rw [if_neg]
  intro hn
  have hv := triple_cheap (show 2 ≤ Fintype.card (Node n) from le_trans (by decide) node_size)
    _ (key_inj P b ω) (Arc P b) u v hn (fun hnext => by
      rw [(next_iff P b ω _ _).mp hnext]
      exact hi ω hω)
  exact h ((cost_eq_one_iff _).mp hv).2

/-- All nonedge moments of degree one vanish in the unordered formulation. -/
theorem edge_zero [LinearOrder (City (Node n))] (hd : 5 ≤ d) (hr : 1 ≤ r)
    (e : StandardSA.Edge (City (Node n))) (h : ¬ unit (Arc P b) e.1.1 e.1.2) :
    PathSplitLift.moments r μ (x (fun ω => tripleKey (key P b ω))) {e} = 0 := by
  rw [PathSplitLift.moments,if_pos (by simp only [card_singleton]; omega)]
  simp only [PathSplitLift.monomial,prod_singleton,PathSplitLift.edgeValue,map_add,
    arc_zero hz hd _ _ h,arc_zero hz hd _ _ (mt unit_symm.mp h),add_zero]

#print axioms tour_penalty
#print axioms path_moments
#print axioms edge_zero
end
end XorTour
