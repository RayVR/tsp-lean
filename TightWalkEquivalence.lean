import TightSupportCosts
import TightWalkTour
import MetricWalkBudget

/-!
# Walk budgets on tight cuts of a real subtour point

Fix a point. Test the metric bound on all costs that make this point optimal.
A single list of walks suffices for all these costs.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts RailBridge CutObjectives TSPRealTours

/-- The list can repeat walks. Each tight cut has mean at most eight thirds. -/
theorem optimal_metric_iff_tight_walks {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (r : V) {x : V → V → ℝ} (hx : SubtourFeasible x) :
    (∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∀ z, SubtourFeasible z → objective c x ≤ objective c z) →
      ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4 / 3 * objective c x) ↔
    ∃ q : ℕ, 0 < q ∧ ∃ H : Fin (3 * q) → V → V → ℕ,
      (∀ i u v, H i u v = H i v u) ∧
      (∀ i u v, x u v = 0 → H i u v = 0) ∧
      (∀ i f, PathSubtour.Nonconstant f →
        2 ≤ railCut (H i) f ∧ Even (railCut (H i) f)) ∧
      ∀ S, IsTightCut x S → (∑ i, railCut (H i) (fun u => decide (u ∈ S))) ≤ 8 * q := by
  refine ⟨?_, tour_of_tight_walks r hx⟩
  intro hopt
  classical
  let J := {a : Finset (V × V) × Finset (V × V) //
    EvenState id a.1 ∧ Connected id (a.1 ∪ a.2) ∧ ∀ e ∈ a.1 ∪ a.2, x e.1 e.2 ≠ 0}
  let m : J → V × V → ℕ := fun a e =>
    (if e ∈ a.val.1 then 1 else 0) + 2 * (if e ∈ a.val.2 then 1 else 0)
  let H0 : J → V → V → ℕ := fun a u v => m a (u, v) + m a (v, u)
  let L : J → Finset V → ℕ := fun a S =>
    if IsTightCut x S then railCut (H0 a) (fun u => decide (u ∈ S)) else 0
  let T : Finset (Finset V) := univ.filter (IsTightCut x)
  have hc : ∀ w : Finset V → ℝ, (∀ S, 0 ≤ w S) →
      ∃ a : J, (∑ S : Finset V, (L a S : ℝ) * w S) ≤
        ∑ S : Finset V, ((8 : ℕ) : ℝ) / 3 * w S := by
    intro w hw
    obtain ⟨s, F, hs, hconn, hsupp, hcost⟩ :=
      priced_tight_support r hx hopt T (fun S hS => (mem_filter.mp hS).2) w hw
    let a : J := ⟨(s, F), hs, hconn, hsupp⟩
    refine ⟨a, ?_⟩
    have hlhs : (∑ S : Finset V, (L a S : ℝ) * w S) =
        ∑ S ∈ T, (railCut (H0 a) (fun u => decide (u ∈ S)) : ℝ) * w S := by
      simp only [T, L, sum_filter, Nat.cast_ite, Nat.cast_zero, ite_mul, zero_mul]
    have hcut (S : Finset V) :
        (railCut (H0 a) (fun u => decide (u ∈ S)) : ℝ) * w S =
          ∑ e : V × V, (m a e : ℝ) * (w S * CutObjectives.delta S e.1 e.2) := by
      have hsym := symm_cut (m a) (fun u => decide (u ∈ S))
      change (railCut (fun u v => m a (u, v) + m a (v, u)) (fun u => decide (u ∈ S)) : ℝ) * w S = _
      rw [hsym, Nat.cast_sum, sum_mul]
      refine sum_congr rfl fun e _ => ?_
      have hdelta :
          ((if decide (e.1 ∈ S) ≠ decide (e.2 ∈ S) then (1 : ℕ) else 0 : ℕ) : ℝ) =
            CutObjectives.delta S e.1 e.2 := by
        unfold CutObjectives.delta
        split_ifs <;> norm_num
      rw [Nat.cast_mul, hdelta]
      ring
    have hexch :
        (∑ S ∈ T, (railCut (H0 a) (fun u => decide (u ∈ S)) : ℝ) * w S) =
          (∑ e ∈ s, ∑ S ∈ T, w S * CutObjectives.delta S e.1 e.2) +
          2 * (∑ e ∈ F, ∑ S ∈ T, w S * CutObjectives.delta S e.1 e.2) := by
      simp_rw [hcut]
      rw [sum_comm]
      have hfactor :
          (∑ e : V × V, ∑ S ∈ T, (m a e : ℝ) * (w S * CutObjectives.delta S e.1 e.2)) =
            ∑ e : V × V, (m a e : ℝ) * (∑ S ∈ T, w S * CutObjectives.delta S e.1 e.2) :=
        sum_congr rfl fun e _ => (mul_sum _ _ _).symm
      rw [hfactor]
      simp only [m, a, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero, add_mul, mul_assoc, ite_mul, one_mul, zero_mul,
        sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_sum]
    have hsub : (∑ S ∈ T, 8 / 3 * w S) ≤ ∑ S : Finset V, ((8 : ℕ) : ℝ) / 3 * w S := by
      have hcast : ∀ S : Finset V, ((8 : ℕ) : ℝ) / 3 * w S = 8 / 3 * w S := by
        intro S; norm_num
      simp_rw [hcast]
      exact sum_le_univ_sum_of_nonneg fun S => mul_nonneg (by norm_num) (hw S)
    rw [hlhs, hexch]
    exact hcost.trans hsub
  obtain ⟨q, hq, f, hf⟩ := uniform_load 3 (by decide) L (fun _ => 8) hc
  refine ⟨q, hq, fun i => H0 (f i), ?_, ?_, ?_, ?_⟩
  · intro i u v
    exact Nat.add_comm _ _
  · intro i u v hx0
    have hm_zero (p q' : V) (hpq : x p q' = 0) : m (f i) (p, q') = 0 := by
      have hnot : (p, q') ∉ (f i).val.1 ∪ (f i).val.2 := fun hmem =>
        (f i).property.2.2 (p, q') hmem hpq
      have h1 : (p, q') ∉ (f i).val.1 := fun h => hnot (mem_union_left _ h)
      have h2 : (p, q') ∉ (f i).val.2 := fun h => hnot (mem_union_right _ h)
      simp [m, h1, h2]
    have hvu : x v u = 0 := by rw [hx.symm v u]; exact hx0
    simp [H0, hm_zero u v hx0, hm_zero v u hvu]
  · intro i g hg
    exact state_cut (f i).val.1 (f i).val.2 (f i).property.1 (f i).property.2.1 g hg
  · intro S hS
    have hle := hf S
    simp only [L, if_pos hS] at hle
    simpa [Nat.mul_comm] using hle

#print axioms optimal_metric_iff_tight_walks

end RailBridge.Subdivision
