import MixedFarkas
import TourSymmetry
import FactorOptimum
import TripleProjection
import ResidualSlack

/-!
# Metric domination by turns

A detour replaces the edge from b to a with a path through v.
The two directions have the same cost after symmetrization.
A finite alternative gives a single distribution on tours for all symmetric metrics.
-/

namespace FractionalCuts
open Finset TourHull
open scoped Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private def detourRow (t : V × V × V) : V × V → ℝ :=
  if t.2.1 = t.2.2 then 0 else
    Pi.single (t.1, t.2.1) 1 + Pi.single (t.2.2, t.1) 1 - Pi.single (t.2.2, t.2.1) 1

private def undirectedCost (d : V × V → ℝ) (i j : V) : ℝ :=
  if i = j then 0 else d (i, j) + d (j, i)

private theorem metric_of_detour_rows (hn : 3 ≤ Fintype.card V) (d : V × V → ℝ)
    (hd : ∀ t, 0 ≤ detourRow t ⬝ᵥ d) :
    (∀ i, undirectedCost d i i = 0) ∧
    (∀ i j, undirectedCost d i j = undirectedCost d j i) ∧
    (∀ i j, 0 ≤ undirectedCost d i j) ∧
    (∀ i j k, undirectedCost d i k ≤ undirectedCost d i j + undirectedCost d j k) := by
  have tri (i j k : V) (hik : i ≠ k) : d (i,k) ≤ d (i,j) + d (j,k) := by
    have h := hd (j,k,i)
    simp only [detourRow, if_neg hik.symm, sub_dotProduct, add_dotProduct,
      single_dotProduct, one_mul] at h
    linarith
  have diag (i : V) : undirectedCost d i i = 0 := by simp [undirectedCost]
  have sym (i j : V) : undirectedCost d i j = undirectedCost d j i := by
    by_cases h : i = j
    · rw [h]
    simp only [undirectedCost, if_neg h, if_neg (Ne.symm h), add_comm]
  have nn (i j : V) : 0 ≤ undirectedCost d i j := by
    by_cases h : i = j
    · rw [h, diag]
    obtain ⟨k, hk⟩ := card_pos.mp (show 0 < ({i,j} : Finset V)ᶜ.card by
      rw [card_compl, card_pair h]; omega)
    simp only [mem_compl, mem_insert, mem_singleton, not_or] at hk
    rw [undirectedCost, if_neg h]
    linarith only [tri k i j hk.2, tri k j i hk.1]
  refine ⟨diag, sym, nn, ?_⟩
  intro i j k
  by_cases hik : i = k
  · rw [hik, diag]
    exact add_nonneg (nn _ _) (nn _ _)
  by_cases hij : i = j
  · rw [hij, diag, zero_add]
  by_cases hjk : j = k
  · rw [hjk, diag, add_zero]
  simp only [undirectedCost, if_neg hik, if_neg hij, if_neg hjk]
  linarith only [tri i j k hik, tri k j i (Ne.symm hik)]

private theorem undirected_value {x : V → V → ℝ} (hx : SubtourFeasible x)
    (d : V × V → ℝ) :
    objective (undirectedCost d) x = (fun e : V × V => x e.1 e.2) ⬝ᵥ d := by
  have term (i j : V) : undirectedCost d i j * x i j = x i j * d (i,j) + x j i * d (j,i) := by
    by_cases h : i = j
    · simp [h, hx.diag_zero]
    rw [undirectedCost, if_neg h, hx.symm j i]
    ring
  unfold objective dotProduct
  simp only [Fintype.sum_prod_type, term, sum_add_distrib]
  rw [sum_comm (f := fun i j => x j i * d (j,i))]
  ring

private def armMass (a : V × V × V → ℝ) (v i j : V) : ℝ :=
  if i = j then 0 else a (v,i,j)

private theorem detour_entry (a : V × V × V → ℝ) (i j : V) :
    (∑ t, a t * detourRow t (i,j)) =
      (∑ k, armMass a i j k) + (∑ k, armMass a j k i) - ∑ k, armMass a k j i := by
  have term (v b c : V) : a (v,b,c) * detourRow (v,b,c) (i,j) =
      (if i = v ∧ j = b then armMass a v b c else 0) +
      (if i = c ∧ j = v then armMass a v b c else 0) -
      (if i = c ∧ j = b then armMass a v b c else 0) := by
    by_cases h : b = c
    · simp [h, detourRow, armMass]
    simp [armMass, detourRow, h, Pi.single_apply, mul_ite, mul_add, mul_sub]
  simp only [Fintype.sum_prod_type, term, sum_sub_distrib, sum_add_distrib,
    ite_and, sum_ite_irrel, sum_const_zero, Fintype.sum_ite_eq]

/-- The same distribution of tours and array of turns work for all metrics. -/
private theorem metric_detours (hn : 3 ≤ Fintype.card V) (r : V)
    {x : V → V → ℝ} (hx : SubtourFeasible x) (ρ : ℝ)
    (h : ∀ c : V → V → ℝ, (∀ i, c i i = 0) → (∀ i j, c i j = c j i) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
        ∃ z ∈ points r, objective c z ≤ ρ * objective c x) :
    ∃ T : V → V → V → ℝ,
      (∀ v a b, 0 ≤ T v a b) ∧ (∀ v a b, T v a b = T v b a) ∧
      (∀ v a, T v a a = 0) ∧
      residual (fun i j => ρ * x i j) T ∈ convexHull ℝ (points r) := by
  classical
  letI := (points_finite r).fintype
  let H (z : points r) := fun e : V × V => z.val e.1 e.2 - ρ * x e.1 e.2
  have halt (d : V × V → ℝ) (hd : ∀ t, 0 ≤ detourRow t ⬝ᵥ d) :
      ∃ z, H z ⬝ᵥ d ≤ 0 := by
    obtain ⟨h0, hs, hp, ht⟩ := metric_of_detour_rows hn d hd
    obtain ⟨z, hz, hbound⟩ := h _ h0 hs hp ht
    refine ⟨⟨z, hz⟩, ?_⟩
    rw [undirected_value hz.1, undirected_value hx] at hbound
    change ((fun e : V × V => z e.1 e.2) -
      ρ • (fun e : V × V => x e.1 e.2)) ⬝ᵥ d ≤ 0
    rwa [sub_dotProduct, smul_dotProduct, smul_eq_mul, sub_nonpos]
  obtain ⟨a, p, ha, hp, hs, he⟩ := MixedFarkas.mixed_alternative detourRow H halt
  let y := ∑ z : points r, p z • z.val
  have hy : y ∈ convexHull ℝ (points r) :=
    mem_convexHull_iff_exists_fintype.mpr
      ⟨points r, inferInstance, p, Subtype.val, hp, hs, fun z => z.property, rfl⟩
  let T v i j := (armMass a v i j + armMass a v j i) / 2
  have hmass (v i j : V) : 0 ≤ armMass a v i j := by unfold armMass; split <;> simp [ha]
  refine ⟨T, fun v i j => div_nonneg (add_nonneg (hmass v i j) (hmass v j i)) (by norm_num),
    fun v i j => by unfold T; rw [add_comm], fun v i => by simp [T, armMass], ?_⟩
  have hedges (i j) :
      y i j - ρ * x i j + ((∑ k, armMass a i j k) + (∑ k, armMass a j k i) -
        ∑ k, armMass a k j i) = 0 := by
    have h' := he (i,j)
    rw [detour_entry] at h'
    simp only [H, mul_sub, sum_sub_distrib, ← sum_mul, hs, one_mul] at h'
    simpa only [y, sum_apply, Pi.smul_apply, smul_eq_mul] using h'
  suffices residual (fun i j => ρ * x i j) T = y by rwa [this]
  funext i j
  have rev := hedges j i
  rw [(hull_feasible hy).symm j i, hx.symm j i] at rev
  simp only [residual, T, used, joined, ← sum_div, sum_add_distrib]
  linarith only [hedges i j, rev]

/-- For each center, the two orders of each turn give total mass `2 * (ρ - 1)`.
The identity uses only the two sets of degree equations. -/
theorem detour_totals {x : V → V → ℝ} {ρ : ℝ} {T : V → V → V → ℝ}
    (hx : SubtourFeasible x)
    (ht : ∀ v a b, 0 ≤ T v a b) (hd : ∀ v a, T v a a = 0)
    (hy : SubtourFeasible (residual (fun i j => ρ * x i j) T)) :
    (∀ v a, T v v a = 0) ∧ ∀ v, ∑ a, used T v a = 2 * (ρ - 1) := by
  constructor
  · intro v a
    have hz := hy.diag_zero v
    have hj : joined T v v = 0 := by simp [joined, hd]
    rw [residual, hx.diag_zero, hj] at hz
    have hu : used T v v = 0 := by linarith
    exact (sum_eq_zero_iff_of_nonneg (fun b _ => ht v v b)).mp hu a (mem_univ _)
  intro v
  have hr := hy.row_sum v
  have hj : (∑ b, joined T v b) = ∑ i, used T i v := by
    simp only [joined, used]
    exact sum_comm
  simp only [residual, sum_add_distrib, sum_sub_distrib, ← mul_sum, hx.row_sum, hj] at hr
  linarith

/-- For a specified point and factor, the metric bound has an equivalent form.
One nonnegative array of turns must give a residual in the tour hull. -/
theorem metric_detours_iff (hn : 3 ≤ Fintype.card V) (r : V)
    {x : V → V → ℝ} (hx : SubtourFeasible x) (ρ : ℝ) :
    (∀ c : V → V → ℝ, (∀ i, c i i = 0) → (∀ i j, c i j = c j i) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
        ∃ z ∈ points r, objective c z ≤ ρ * objective c x) ↔
    ∃ T : V → V → V → ℝ,
      (∀ v a b, 0 ≤ T v a b) ∧ (∀ v a b, T v a b = T v b a) ∧
      (∀ v a, T v a a = 0) ∧ (∀ v a, T v v a = 0) ∧
      (∀ v, ∑ a, used T v a = 2 * (ρ - 1)) ∧
      residual (fun i j => ρ * x i j) T ∈ convexHull ℝ (points r) := by
  constructor
  · intro h
    obtain ⟨T, hT, hs, hd, hy⟩ := metric_detours hn r hx ρ h
    obtain ⟨hz, ht⟩ := detour_totals hx hT hd (hull_feasible hy)
    exact ⟨T, hT, hs, hd, hz, ht, hy⟩
  rintro ⟨T, hT, hs, _, _, _, hy⟩ c _ hc _ htri
  obtain ⟨z, hz, hle⟩ := minimum_of_mixture hy c
  refine ⟨z, hz, hle.trans ?_⟩
  have h := residual_slack (x := fun i j => ρ * x i j) c hc hs
  rw [CutObjectives.objective_comm c _, CutObjectives.objective_mul,
    CutObjectives.objective_comm x c] at h
  linarith only [h, payment_slack_nonneg c hc htri hT]

/-- A full pairing uses a fixed fraction of each incident edge.
This recovers the convex combination with the shortcut table. -/
theorem FullTurns.mix_residual {x : V → V → ℝ} {T : V → V → V → ℝ}
    (h : FullTurns x T) (hx : SubtourFeasible x) (s : ℝ) :
    residual (fun i j => (1+s) * x i j) (fun v a b => s * T v a b) = mix x T s := by
  have hu (i j : V) : used (fun v a b => s * T v a b) i j = s * x i j := by
    rw [← h.rows i j, used, used, mul_sum]
  funext i j
  rw [residual, hu, hu, hx.symm j i, mix, joined, joined, ← mul_sum]
  ring

#print axioms detour_totals
#print axioms metric_detours_iff
#print axioms FullTurns.mix_residual

end
end FractionalCuts
