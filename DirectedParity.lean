import DirectedCharge
import DirectedOrder
import OrderDegree
import StepAllowed
import ParityGap
import CellDirection

/-!
Parity instances give a linear directed tour gap at all fixed SOS orders.
-/

namespace XorTour

open XorExpansion XorCharacters OrderedCycle TSPRealTours Finset

noncomputable section

variable {n d r : ℕ} {P : Ports n} {b : Eqn n → Bool}

private theorem sos_decidableEq_irrel {W : Type} [Fintype W]
    (a b : DecidableEq W) {r : ℕ} {y : Finset (W × W) → ℝ}
    (h : @DirectedGap.DirectedSOS W inferInstance a r y) :
    @DirectedGap.DirectedSOS W inferInstance b r y := by
  have hab : a=b := Subsingleton.elim _ _
  subst b
  exact h

/-- The parity graph gives a directed metric with costs zero, one, and two. -/
def directedCost (P : Ports n) (b : Eqn n → Bool) : Node n → Node n → ℝ :=
  DirectedCharge.cost (Arc P b)

theorem directedCost_zero (P : Ports n) (b : Eqn n → Bool) (u : Node n) :
    directedCost P b u u = 0 := DirectedCharge.cost_zero _ _

theorem directedCost_pos (P : Ports n) (b : Eqn n → Bool) {u v : Node n}
    (huv : u ≠ v) : 1 ≤ directedCost P b u v := DirectedCharge.cost_pos _ huv

theorem directedCost_triangle (P : Ports n) (b : Eqn n → Bool) (u v w : Node n) :
    directedCost P b u w ≤ directedCost P b u v + directedCost P b v w :=
  DirectedCharge.cost_triangle _ _ _ _

variable [NeZero n]

/-- Each integral tour uses `n / 32` or more arcs of cost two. -/
theorem directed_tour_lower
    (hb : ∀ ω, n ≤ (univ.filter fun i => parity P ω i ≠ b i).card)
    {a : Node n} {l : List (Node n)} (ht : IsTour a l) :
    (3481*n : ℝ) + n/32 ≤ pathCost (directedCost P b) a l a := by
  obtain ⟨D,R,hD,ha,ho,hi,hne⟩ :=
    DirectedCharge.tour_reduction (Arc P b) (node_size (n := n)) ht
  have hbad : (n : ℝ) ≤ 16*D.card := by
    exact_mod_cast (hb _).trans (violation_count ha ho hi hne)
  rw [node_card] at hD
  change (3481*n : ℝ) + n/32 ≤
    pathCost (DirectedCharge.cost (Arc P b)) a l a
  norm_num [Nat.cast_mul] at hD ⊢
  linarith

variable {μ : ((Var n → Bool) → ℝ) →ₗ[ℝ] ℝ}

private theorem arc_zero
    (hz : ∀ (i : Eqn n) (f : (Var n → Bool) → ℝ), f ∈ degreeSpace d →
      (∀ ω, f ω=0 ∨ f ω=1) →
      (∀ ω, parity P ω i=b i → f ω=0) → μ f=0)
    (hd : 5 ≤ d) (u v : Node n) (h : ¬Arc P b u v) :
    μ (x (key P b) u v) = 0 := by
  obtain ⟨i,hi⟩ := step_allowed P b u
  apply hz i _ (degreeSpace_mono hd ((local_key P b).arc u v))
  · intro ω
    unfold x
    split <;> simp
  · intro ω hω
    unfold x
    rw [if_neg]
    intro hn
    have hv : v = step P b ω u := (next_iff P b ω u v).mp hn
    exact h (hv ▸ hi ω hω)

/-- The parity functional gives a directed SOS point of baseline cost. -/
theorem directed_moments
    (hnorm : μ 1=1) (hpos : ∀ z ∈ degreeSpace d, 0 ≤ μ (z^2))
    (hz : ∀ (i : Eqn n) (f : (Var n → Bool) → ℝ), f ∈ degreeSpace d →
      (∀ ω, f ω=0 ∨ f ω=1) →
      (∀ ω, parity P ω i=b i → f ω=0) → μ f=0)
    (hr : 1 ≤ r) (hrd : 15*r ≤ d) :
    ∃ y : Finset ((Node n) × (Node n)) → ℝ,
      DirectedGap.DirectedSOS r y ∧
      (∑ u : Node n, ∑ v : Node n, directedCost P b u v*y {(u,v)}) = 3481*n := by
  let nodeDecidableEq : DecidableEq (Node n) := inferInstance
  letI : LinearOrder (Node n) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  letI : DecidableEq (Node n) := nodeDecidableEq
  let y := DirectedGap.cycleMoments r μ (x (key P b))
  have hlocal := local_key P b
  have hsos : DirectedGap.DirectedSOS r y := by
    have hraw :=
      directed_feasible (node_size (n := n)) (key P b) (key_inj P b) r 15 hr
      degreeSystem μ hnorm (fun z hz => hpos z (degreeSpace_mono hrd hz))
      (fun u v => degreeSpace_mono (by decide : 5 ≤ 15) (hlocal.arc u v))
      (fun a c _ u v => hlocal.path a c u v)
    exact sos_decidableEq_irrel _ _ hraw
  refine ⟨y,hsos,?_⟩
  simp_rw [y,singleton_cycleMoment (key P b) r hr μ]
  calc
    (∑ u : Node n, ∑ v : Node n, directedCost P b u v * μ (x (key P b) u v)) =
        ∑ u : Node n, ∑ v : Node n, μ (x (key P b) u v) := by
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      by_cases huv : u=v
      · subst v
        have hx : x (key P b) u u = 0 := by
          funext ω
          simp [x,next]
        rw [hx,map_zero]
        simp
      · by_cases hA : Arc P b u v
        · simp [directedCost,DirectedCharge.cost,huv,hA]
        · have hz' := arc_zero hz (by omega) u v hA
          rw [hz']
          simp
    _ = ∑ u : Node n, μ (∑ v : Node n, x (key P b) u v) := by
      refine sum_congr rfl fun u _ => ?_
      rw [map_sum]
    _ = ∑ _u : Node n, μ 1 := by
      refine sum_congr rfl fun u _ => ?_
      apply congrArg μ
      funext ω
      simp only [Finset.sum_apply,Pi.one_apply]
      exact x_row_sum ((node_size (n := n)).trans' (by decide))
        (key P b) (key_inj P b) u ω
    _ = 3481*n := by
      rw [hnorm]
      simp [node_card]

/-- Fixed directed SOS orders have a linear integral gap on one metric table. -/
theorem directed_parity_gap {d n : ℕ} (hd : 1 ≤ d)
    (hsize : 2^65*(8*(15*d)) ≤ n) :
    ∃ (P : Ports n) (b : Eqn n → Bool),
      (∀ u, directedCost P b u u=0) ∧
      (∀ u v, u ≠ v → 1 ≤ directedCost P b u v) ∧
      (∀ u v w, directedCost P b u w ≤ directedCost P b u v + directedCost P b v w) ∧
      (∀ a l, IsTour a l →
        (3481*n : ℝ) + n/32 ≤ pathCost (directedCost P b) a l a) ∧
      ∀ r, 1 ≤ r → r ≤ d →
        ∃ y : Finset ((Node n) × (Node n)) → ℝ,
          DirectedGap.DirectedSOS r y ∧
          (∑ u : Node n, ∑ v : Node n, directedCost P b u v*y {(u,v)}) = 3481*n := by
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨P,b,μ,hweight,hmin,hnorm,hpos,hz⟩ :=
    parity_gap (d := 15*d) (by omega) hsize
  have hb : ∀ x, n ≤ (univ.filter fun i => parity P x i ≠ b i).card :=
    fun x => hweight.trans (hmin x)
  refine ⟨P,b,directedCost_zero P b,?_,directedCost_triangle P b,?_,?_⟩
  · exact fun _ _ h => directedCost_pos P b h
  · exact fun _ _ ht => directed_tour_lower hb ht
  · intro r hr hrd
    exact directed_moments hnorm hpos hz hr (Nat.mul_le_mul_left 15 hrd)

#print axioms directed_tour_lower
#print axioms directed_moments
#print axioms directed_parity_gap

end

end XorTour
