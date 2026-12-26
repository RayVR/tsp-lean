import PairedPrices
import SupportClosure
import TourHull
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice

/-!
# A maximum normalized metric

Normalize the cost of a specified subtour point to one.
The minimum tour cost attains a maximum on this compact set of metrics.
-/

namespace FractionalCuts

open Finset Set TSPRealTours TourHull CutObjectives

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private theorem continuous_cost_objective (x : V → V → ℝ) :
    Continuous (fun c : V → V → ℝ ↦ objective c x) := by
  unfold objective
  fun_prop

/-- The cost of a feasible point is at least twice each distance. -/
theorem metric_edge_bound {x : V → V → ℝ} (hx : SubtourFeasible x)
    (c : V → V → ℝ) (hc0 : ∀ a, c a a = 0)
    (hcs : ∀ a b, c a b = c b a)
    (hct : ∀ a b d, c a d ≤ c a b + c b d) (a b : V) :
    2 * c a b ≤ objective c x := by
  have hspan := hx.span (fun i ↦ c a i) a b
  have hpoint (i j : V) : |c a i - c a j| ≤ c i j := by
    rw [abs_le]
    constructor
    · have h := hct a i j
      linarith
    · have h := hct a j i
      rw [hcs j i] at h
      linarith
  have hmono := HalfCuts.objective_mono hx hpoint
  rw [hc0] at hspan
  linarith

/-- The largest ratio bounds the minimum tour cost for each metric.
The tour in the last clause can change with the metric. -/
theorem metric_maximum
    (hn : 3 ≤ Fintype.card V) (r : V)
    {x : V → V → ℝ} (hx : SubtourFeasible x)
    (d : V → V → ℝ)
    (hd0 : ∀ a, d a a = 0)
    (hds : ∀ a b, d a b = d b a)
    (hdn : ∀ a b, 0 ≤ d a b)
    (hdt : ∀ a b e, d a e ≤ d a b + d b e)
    (ρ : ℝ)
    (hgap : ∀ l, IsTour r l →
      ρ * objective d x < pathCost d r l r) :
    ∃ (c : V → V → ℝ) (t : ℝ),
      (∀ a, c a a = 0) ∧
      (∀ a b, c a b = c b a) ∧
      (∀ a b, 0 ≤ c a b) ∧
      (∀ a b e, c a e ≤ c a b + c b e) ∧
      objective c x = 1 ∧
      ρ < t ∧
      (∀ z ∈ points r, t ≤ objective c z) ∧
      (∃ z ∈ points r, objective c z = t) ∧
      ∀ D : V → V → ℝ,
        (∀ a, D a a = 0) →
        (∀ a b, D a b = D b a) →
        (∀ a b, 0 ≤ D a b) →
        (∀ a b e, D a e ≤ D a b + D b e) →
        ∃ z ∈ points r, objective D z ≤ t * objective D x := by
  classical
  let l₀ : List V := (univ.erase r).toList
  have hl₀ : IsTour r l₀ := by
    refine ⟨nodup_toList _, by simp [l₀], ?_⟩
    intro v
    by_cases hv : v = r
    · exact Or.inl hv
    · exact Or.inr (by simp [l₀, hv])
  obtain ⟨y₀, hy₀, _⟩ := mem_of_tour hn hl₀
  letI := (points_finite r).fintype
  have he : (univ : Finset (points r)).Nonempty := ⟨⟨y₀, hy₀⟩, mem_univ _⟩
  let K := {c : V → V → ℝ | (∀ a, c a a = 0) ∧
    (∀ a b, c a b = c b a) ∧ (∀ a b, 0 ≤ c a b) ∧
    (∀ a b e, c a e ≤ c a b + c b e) ∧ objective c x = 1}
  have hclosed : IsClosed K := by
    simp only [K, setOf_and, setOf_forall]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))
    · exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le continuous_const (by fun_prop)
    · exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)
    exact isClosed_eq (continuous_cost_objective x) continuous_const
  have hbox : K ⊆ Set.Icc 0 (fun _ _ => (1/2 : ℝ)) := by
    rintro c ⟨hc0, hcs, hcn, hct, hcx⟩
    refine ⟨hcn, fun a b => ?_⟩
    have hb := metric_edge_bound hx c hc0 hcs hct a b
    change c a b ≤ 1/2
    linarith
  have hk : IsCompact K := isCompact_Icc.of_isClosed_subset hclosed hbox
  have scale (D : V → V → ℝ) (h0 : ∀ a, D a a = 0)
      (hs : ∀ a b, D a b = D b a) (hp : ∀ a b, 0 ≤ D a b)
      (ht : ∀ a b e, D a e ≤ D a b + D b e) (hD : D ≠ 0) :
      0 < objective D x ∧ ∃ C ∈ K, ∀ z, objective D z = objective D x * objective C z := by
    let A := objective D x
    have ha : 0 < A := by
      refine lt_of_le_of_ne (objective_nonneg_of_entries hx hp) fun hz => hD ?_
      funext a b
      change D a b = 0
      have hb := metric_edge_bound hx D h0 hs ht a b
      change 0 = objective D x at hz
      linarith [hp a b]
    refine ⟨ha, (fun i j => A⁻¹ * D i j), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp [h0]
    · exact fun i j => congrArg (A⁻¹ * ·) (hs i j)
    · exact fun i j => mul_nonneg (by positivity) (hp i j)
    · intro i j k
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (ht i j k) (by positivity)
    · rw [objective_mul]
      exact inv_mul_cancel₀ ha.ne'
    intro z
    rw [objective_mul, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  have hstrict (z : points r) : ρ * objective d x < objective d z.val := by
    obtain ⟨l, hl, hcost⟩ := z.property.2.2
    rw [hcost d hds]
    exact hgap l hl
  have hd : d ≠ 0 := by
    intro hz
    have h := hstrict ⟨y₀, hy₀⟩
    simp [hz, objective] at h
  obtain ⟨hdx, C, hC, heq⟩ := scale d hd0 hds hdn hdt hd
  let m (c : V → V → ℝ) := univ.inf' he fun z : points r => objective c z.val
  have hm : Continuous m :=
    Continuous.finset_inf'_apply (f := fun z : points r => fun c => objective c z.val)
      he fun z _ => continuous_cost_objective z.val
  obtain ⟨c, hc, hmax⟩ := hk.exists_isMaxOn ⟨C, hC⟩ hm.continuousOn
  have hgap' : ρ < m C := by
    obtain ⟨z, _, hz⟩ := exists_mem_eq_inf' he (fun z : points r => objective C z.val)
    have h := hstrict z
    rw [heq z.val, mul_comm ρ] at h
    exact ((mul_lt_mul_left hdx).mp h).trans_eq hz.symm
  obtain ⟨z, _, hz⟩ := exists_mem_eq_inf' he (fun z : points r => objective c z.val)
  refine ⟨c, m c, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2,
    hgap'.trans_le (hmax hC), ?_, ⟨z.val, z.property, hz.symm⟩, ?_⟩
  · intro y hy
    exact inf'_le (fun z : points r => objective c z.val) (mem_univ ⟨y, hy⟩)
  intro D h0 hs hp ht
  by_cases hD : D = 0
  · exact ⟨y₀, hy₀, by simp [hD, objective]⟩
  obtain ⟨hDx, E, hE, hval⟩ := scale D h0 hs hp ht hD
  obtain ⟨u, _, hu⟩ := exists_mem_eq_inf' he (fun u : points r => objective E u.val)
  refine ⟨u.val, u.property, ?_⟩
  rw [hval u.val, mul_comm (m c)]
  exact mul_le_mul_of_nonneg_left (hu.symm.trans_le (hmax hE)) hDx.le

#print axioms metric_edge_bound
#print axioms metric_maximum

end

end FractionalCuts
