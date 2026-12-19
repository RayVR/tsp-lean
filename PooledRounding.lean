import AverageRepair
import FractionalCuts
import JointFee
import ParityBudget
import PricedForest
import RealTourExchange

/-!
# Metric tours from pooled rounding of directed cycle covers

Each index `i` has a permutation `σ i : Equiv.Perm V` on the finite vertex set `V`.
Its directed edge set is `univ.image fun v => (v, σ i v)` in `V × V`.
A directed 2-cycle between `v` and `w` puts `(v, w)` and `(w, v)` in this set.
This gives a doubled edge without a simple two-factor condition.

The `RailBridge.joint_fee` theorem gives repair sets for all indices from `RailBridge.PartitionBounds`.
Two copies of each repair edge connect each directed cycle cover into an even connected multigraph.
The `RailBridge.parity_completion_tour` theorem then gives a metric tour for each index.
One index has cost equal to or less than the weighted mean of all indices.
-/

namespace PooledRounding

open Finset
open scoped BigOperators

noncomputable section

/-- Directed edge set of one permutation on `V`. -/
def factorEdges {V : Type} [Fintype V] [DecidableEq V] (σ : Equiv.Perm V) : Finset (V × V) :=
  univ.image fun v => (v, σ v)

/-- Undirected marginal matrix of a weighted family of permutations. -/
def factorMarginal {V I : Type} [Fintype I] [DecidableEq V]
    (μ : I → ℝ) (σ : I → Equiv.Perm V) (v w : V) : ℝ :=
  ∑ i : I, μ i * ((if σ i v = w then (1 : ℝ) else 0) + (if σ i w = v then 1 else 0))

/-- Membership of an ordered pair in `factorEdges σ`. -/
theorem mem_factorEdges {V : Type} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (v w : V) :
    (v, w) ∈ factorEdges σ ↔ σ v = w := by
  simp [factorEdges]

/-- The marginal matrix `factorMarginal μ σ` is symmetric. -/
theorem factorMarginal_symm {V I : Type} [Fintype I] [DecidableEq V]
    (μ : I → ℝ) (σ : I → Equiv.Perm V) (v w : V) :
    factorMarginal μ σ v w = factorMarginal μ σ w v := by
  unfold factorMarginal
  refine sum_congr rfl fun i _ => ?_
  ring

/-- Nonnegative weights give a nonnegative marginal matrix. -/
theorem factorMarginal_nonneg {V I : Type} [Fintype I] [DecidableEq V]
    {μ : I → ℝ} (hμ0 : ∀ i, 0 ≤ μ i) (σ : I → Equiv.Perm V) (v w : V) :
    0 ≤ factorMarginal μ σ v w := by
  unfold factorMarginal
  refine sum_nonneg fun i _ => mul_nonneg (hμ0 i) ?_
  positivity

/-- Permutations with no fixed points give zero diagonal entries in `factorMarginal`. -/
theorem factorMarginal_diag_zero {V I : Type} [Fintype I] [DecidableEq V]
    (μ : I → ℝ) {σ : I → Equiv.Perm V} (hfix : ∀ i v, σ i v ≠ v) (v : V) :
    factorMarginal μ σ v v = 0 := by
  unfold factorMarginal
  apply sum_eq_zero
  intro i _
  simp [hfix i v]

/-- The directed edges of a permutation are an even state on `V × V`. -/
theorem evenState_factorEdges {V : Type} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) :
    RailBridge.EvenState (id : V × V → V × V) (factorEdges σ) := by
  intro f
  unfold factorEdges
  have hinj : ∀ a ∈ (univ : Finset V), ∀ b ∈ (univ : Finset V),
      (a, σ a) = (b, σ b) → a = b := by
    intro a _ b _ h
    exact (Prod.mk.inj h).1
  rw [sum_image hinj]
  change (∑ v : V, (f v + f (σ v))) = 0
  rw [sum_add_distrib, Equiv.sum_comp σ f]
  have htwo : ∀ a : ZMod 2, a + a = 0 := by decide
  exact htwo _

/-- The sum of costs over `factorEdges σ` is equal to `∑ v, c v (σ v)`. -/
theorem sum_factorEdges_cost {V : Type} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (c : V → V → ℝ) :
    (∑ e ∈ factorEdges σ, c e.1 e.2) = ∑ v : V, c v (σ v) := by
  unfold factorEdges
  refine sum_image ?_
  intro a _ b _ h
  exact (Prod.mk.inj h).1

/-- For symmetric costs `c`, the weighted sum of factor costs is equal to
`objective c (factorMarginal μ σ)`. -/
theorem weighted_factorEdges_cost_eq_objective
    {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
    (μ : I → ℝ) (σ : I → Equiv.Perm V)
    {c : V → V → ℝ} (hc : ∀ v w, c v w = c w v) :
    (∑ i : I, μ i * ∑ e ∈ factorEdges (σ i), c e.1 e.2) =
      FractionalCuts.objective c (factorMarginal μ σ) := by
  unfold FractionalCuts.objective factorMarginal
  have hsingle (i : I) :
      (∑ v : V, ∑ w : V,
        c v w * ((if σ i v = w then (1 : ℝ) else 0) + (if σ i w = v then 1 else 0))) =
        2 * ∑ v : V, c v (σ i v) := by
    have hsplit :
        (∑ v : V, ∑ w : V,
          c v w * ((if σ i v = w then (1 : ℝ) else 0) + (if σ i w = v then 1 else 0))) =
          (∑ v : V, ∑ w : V, c v w * (if σ i v = w then (1 : ℝ) else 0)) +
            (∑ v : V, ∑ w : V, c v w * (if σ i w = v then (1 : ℝ) else 0)) := by
      simp_rw [mul_add, sum_add_distrib]
    have h1 :
        (∑ v : V, ∑ w : V, c v w * (if σ i v = w then (1 : ℝ) else 0)) =
          ∑ v : V, c v (σ i v) := by
      refine sum_congr rfl fun v _ => ?_
      simp
    have h2 :
        (∑ v : V, ∑ w : V, c v w * (if σ i w = v then (1 : ℝ) else 0)) =
          ∑ w : V, c w (σ i w) := by
      rw [sum_comm]
      refine sum_congr rfl fun w _ => ?_
      simp [hc (σ i w) w]
    rw [hsplit, h1, h2]
    ring
  calc
    (∑ i : I, μ i * ∑ e ∈ factorEdges (σ i), c e.1 e.2)
        = ∑ i : I, μ i * ∑ v : V, c v (σ i v) := by
      refine sum_congr rfl fun i _ => ?_
      rw [sum_factorEdges_cost]
    _ = (1 / 2 : ℝ) * ∑ i : I, μ i * (2 * ∑ v : V, c v (σ i v)) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      ring
    _ = (1 / 2 : ℝ) * ∑ i : I, μ i *
          (∑ v : V, ∑ w : V,
            c v w * ((if σ i v = w then (1 : ℝ) else 0) + (if σ i w = v then 1 else 0))) := by
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [hsingle i]
    _ = (1 / 2 : ℝ) * ∑ v : V, ∑ w : V,
          c v w * ∑ i : I,
            μ i * ((if σ i v = w then (1 : ℝ) else 0) + (if σ i w = v then 1 else 0)) := by
      congr 1
      calc
        (∑ i : I, μ i *
            (∑ v : V, ∑ w : V,
              c v w * ((if σ i v = w then (1 : ℝ) else 0) + (if σ i w = v then 1 else 0))))
            = ∑ i : I, ∑ v : V, ∑ w : V,
                c v w * (μ i * ((if σ i v = w then (1 : ℝ) else 0) +
                  (if σ i w = v then 1 else 0))) := by
          refine sum_congr rfl fun i _ => ?_
          simp_rw [mul_sum]
          refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
          ring
        _ = ∑ v : V, ∑ w : V, ∑ i : I,
              c v w * (μ i * ((if σ i v = w then (1 : ℝ) else 0) +
                (if σ i w = v then 1 else 0))) := by
          rw [sum_comm]
          refine sum_congr rfl fun v _ => ?_
          rw [sum_comm]
        _ = ∑ v : V, ∑ w : V,
              c v w * ∑ i : I,
                μ i * ((if σ i v = w then (1 : ℝ) else 0) + (if σ i w = v then 1 else 0)) := by
          refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
          rw [← mul_sum]

/-- The `PartitionBounds` condition makes each edge charge nonnegative. -/
theorem charge_nonneg_of_partitionBounds
    {V I E : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype I] [Fintype E] [DecidableEq E]
    {ends : I → E → V × V} {S : I → Finset E} {μ : I → ℝ} {b : E → ℝ}
    (hpb : RailBridge.PartitionBounds ends S μ b) (e : E) :
    0 ≤ b e := by
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  have h := hpb {e} (fun _ _ => v₀) (fun _ _ _ => rfl)
  have himg : (univ.image (fun _ : V => v₀)).card = 1 := by
    rw [image_const univ_nonempty, card_singleton]
  simpa [himg] using h

/-- The sum of the factor objective and two times the edge charges is equal to one `objective`. -/
theorem objective_pooled_charges_eq
    {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
    (μ : I → ℝ) (σ : I → Equiv.Perm V) (b : V × V → ℝ) (c : V → V → ℝ) :
    FractionalCuts.objective c (factorMarginal μ σ) + 2 * ∑ e : V × V, b e * c e.1 e.2 =
      FractionalCuts.objective c (fun v w => factorMarginal μ σ v w + 4 * b (v, w)) := by
  unfold FractionalCuts.objective
  rw [Fintype.sum_prod_type]
  have hsplit :
      (∑ v : V, ∑ w : V, c v w * (factorMarginal μ σ v w + 4 * b (v, w))) =
        (∑ v : V, ∑ w : V, c v w * factorMarginal μ σ v w) +
          4 * ∑ v : V, ∑ w : V, b (v, w) * c v w := by
    rw [mul_sum]
    simp_rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
    ring
  rw [hsplit]
  ring

/-- General pooled rounding limit for a free marginal and edge charges `b`.
The `PartitionBounds` condition gives a metric tour with cost
`objective c (factorMarginal μ σ) + 2 * ∑ e, b e * c e.1 e.2` or less. -/
theorem tour_of_pooled_charges
    {V I : Type} [Fintype V] [Nontrivial V] [DecidableEq V] [Fintype I]
    (r : V)
    {μ : I → ℝ} (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i : I, μ i = 1)
    (σ : I → Equiv.Perm V)
    {b : V × V → ℝ}
    (hpb : RailBridge.PartitionBounds
      (fun _ : I => (id : V × V → V × V))
      (fun i => factorEdges (σ i)) μ b)
    {c : V → V → ℝ}
    (hc : ∀ v w, c v w = c w v) (h0 : ∀ v, c v v = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w) :
    ∃ l, TSPRealTours.IsTour r l ∧
      TSPRealTours.pathCost c r l r ≤
        FractionalCuts.objective c (factorMarginal μ σ) +
          2 * ∑ e : V × V, b e * c e.1 e.2 := by
  have hcn : ∀ v w, 0 ≤ c v w := fun v w => by linarith [h0 v, htri v w v, hc w v]
  obtain ⟨F, hconn, hfee⟩ :=
    RailBridge.joint_fee
      (ends := fun _ : I => (id : V × V → V × V))
      (S := fun i => factorEdges (σ i))
      (p := μ)
      (b := b)
      (fun _ => PricedForest.connected_id_univ)
      hμ0
      hpb
      (fun e : V × V => c e.1 e.2)
      (fun e => hcn e.1 e.2)
  let costBound : I → ℝ := fun i =>
    (∑ e ∈ factorEdges (σ i), c e.1 e.2) + 2 * ∑ e ∈ F i, c e.1 e.2
  obtain ⟨i₀, hi₀⟩ := AverageRepair.exists_le_weighted_average hμ0 hμ1 (f := costBound)
  obtain ⟨l, hl, htour⟩ :=
    RailBridge.parity_completion_tour r (evenState_factorEdges (σ i₀)) (hconn i₀)
  refine ⟨l, hl, ?_⟩
  have havg :
      (∑ i : I, μ i * costBound i) =
        (∑ i : I, μ i * ∑ e ∈ factorEdges (σ i), c e.1 e.2) +
          2 * ∑ i : I, μ i * ∑ e ∈ F i, c e.1 e.2 := by
    simp only [costBound, mul_add, sum_add_distrib]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    ring
  have hle : TSPRealTours.pathCost c r l r ≤ costBound i₀ := htour c hc h0 htri
  have hmarg := weighted_factorEdges_cost_eq_objective μ σ hc
  linarith

/-- General pooled rounding limit for a matrix `x` and ratio `ρ`.
A free marginal and edge charges `b` with `factorMarginal μ σ v w + 4 * b (v, w) ≤ ρ * x v w`
give a metric tour with cost `ρ * objective c x` or less. -/
theorem tour_of_pooled_objective_bound
    {V I : Type} [Fintype V] [Nontrivial V] [DecidableEq V] [Fintype I]
    (r : V)
    {μ : I → ℝ} (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i : I, μ i = 1)
    (σ : I → Equiv.Perm V)
    {b : V × V → ℝ}
    (hpb : RailBridge.PartitionBounds
      (fun _ : I => (id : V × V → V × V))
      (fun i => factorEdges (σ i)) μ b)
    {x : V → V → ℝ} {ρ : ℝ}
    (hdom : ∀ v w, factorMarginal μ σ v w + 4 * b (v, w) ≤ ρ * x v w)
    {c : V → V → ℝ}
    (hc : ∀ v w, c v w = c w v) (h0 : ∀ v, c v v = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w) :
    ∃ l, TSPRealTours.IsTour r l ∧
      TSPRealTours.pathCost c r l r ≤ ρ * FractionalCuts.objective c x := by
  have hcn : ∀ v w, 0 ≤ c v w := fun v w => by linarith [h0 v, htri v w v, hc w v]
  obtain ⟨l, hl, hcost⟩ := tour_of_pooled_charges r hμ0 hμ1 σ hpb hc h0 htri
  refine ⟨l, hl, hcost.trans ?_⟩
  rw [objective_pooled_charges_eq]
  unfold FractionalCuts.objective
  calc
    (1 / 2 : ℝ) * ∑ v : V, ∑ w : V, c v w * (factorMarginal μ σ v w + 4 * b (v, w))
        ≤ (1 / 2 : ℝ) * ∑ v : V, ∑ w : V, c v w * (ρ * x v w) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine sum_le_sum fun v _ => sum_le_sum fun w _ => ?_
      exact mul_le_mul_of_nonneg_left (hdom v w) (hcn v w)
    _ = ρ * ((1 / 2 : ℝ) * ∑ v : V, ∑ w : V, c v w * x v w) := by
      have hterm :
          (∑ v : V, ∑ w : V, c v w * (ρ * x v w)) =
            ρ * ∑ v : V, ∑ w : V, c v w * x v w := by
        simp_rw [mul_sum]
        refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
        ring
      rw [hterm]
      ring

#print axioms evenState_factorEdges
#print axioms weighted_factorEdges_cost_eq_objective
#print axioms tour_of_pooled_charges
#print axioms tour_of_pooled_objective_bound

end

end PooledRounding
