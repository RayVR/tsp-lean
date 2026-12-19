import ParityCharacter
import CutObjectives

/-!
# Even subgraphs on the support of a subtour point

Price the tight cuts. Charge a penalty above the full budget on each edge outside the support.
The maximum of two pseudometrics preserves optimality and enforces the penalty.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts RailBridge CutObjectives TSPRealTours

noncomputable section

/-- The metric bound at an optimum pays for one even subgraph and a double completion. -/
theorem priced_tight_support {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    (r : V) {x : V → V → ℝ} (hx : SubtourFeasible x)
    (hopt : ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∀ z, SubtourFeasible z → objective c x ≤ objective c z) →
      ∃ l, IsTour r l ∧ pathCost c r l r ≤ 4 / 3 * objective c x)
    (L : Finset (Finset V)) (hl : ∀ S ∈ L, IsTightCut x S)
    (w : Finset V → ℝ) (hw : ∀ S, 0 ≤ w S) :
    ∃ s F : Finset (V × V), EvenState id s ∧ Connected id (s ∪ F) ∧
      (∀ e ∈ s ∪ F, x e.1 e.2 ≠ 0) ∧
      let c := fun e : V × V => ∑ S ∈ L, w S * CutObjectives.delta S e.1 e.2
      (∑ e ∈ s, c e) + 2 * (∑ e ∈ F, c e) ≤ ∑ S ∈ L, 8 / 3 * w S := by
  classical
  let d : V → V → ℝ := fun u v => ∑ S ∈ L, w S * CutObjectives.delta S u v
  have hd_symm (u v : V) : d u v = d v u :=
    sum_congr rfl fun S _ => by rw [delta_symm]
  have hd_diag (u : V) : d u u = 0 :=
    sum_eq_zero fun S _ => by simp [CutObjectives.delta]
  have hd_nonneg (u v : V) : 0 ≤ d u v :=
    sum_nonneg fun S _ => mul_nonneg (hw S) (delta_nonneg S u v)
  have hd_tri (u v z : V) : d u z ≤ d u v + d v z := by
    calc
      d u z = ∑ S ∈ L, w S * CutObjectives.delta S u z := rfl
      _ ≤ ∑ S ∈ L, w S * (CutObjectives.delta S u v + CutObjectives.delta S v z) :=
        sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (delta_triangle S u v z) (hw S)
      _ = d u v + d v z := by
        simp_rw [mul_add]
        rw [sum_add_distrib]
  let B : ℝ := ∑ S ∈ L, 8 / 3 * w S
  have hB_nonneg : 0 ≤ B :=
    sum_nonneg fun S _ => mul_nonneg (by norm_num) (hw S)
  let C : ℝ := 1 + B
  have hC_eq : C = 1 + B := rfl
  have hC_nonneg : 0 ≤ C := by linarith
  let p : V × V → ℝ := fun e => if x e.1 e.2 ≠ 0 then d e.1 e.2 else d e.1 e.2 + C
  have hp_nonneg (e : V × V) : 0 ≤ p e := by
    dsimp only [p]
    split_ifs
    · exact hd_nonneg e.1 e.2
    · exact add_nonneg (hd_nonneg e.1 e.2) hC_nonneg
  have hd_le_p (e : V × V) : d e.1 e.2 ≤ p e := by
    dsimp only [p]
    split_ifs
    · exact le_rfl
    · linarith
  have hall : Connected (id : V × V → V × V) univ :=
    fun f hf i j => hf (i, j) (mem_univ _)
  obtain ⟨m, hm_symm, hm_diag, _, hm_tri, hm_edge, hm_comp⟩ :=
    parity_compression id hall r p hp_nonneg
  let c : V → V → ℝ := fun u v => max (d u v) (m u v)
  have hc_symm (u v : V) : c u v = c v u := by
    simp only [c, hd_symm u v, hm_symm u v]
  have hc_diag (u : V) : c u u = 0 := by
    simp only [c, hd_diag u, hm_diag u, max_self]
  have hc_nonneg (u v : V) : 0 ≤ c u v :=
    le_max_of_le_left (hd_nonneg u v)
  have hc_tri (u v z : V) : c u z ≤ c u v + c v z := by
    refine max_le ?_ ?_
    · exact (hd_tri u v z).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
    · exact (hm_tri u v z).trans (add_le_add (le_max_right _ _) (le_max_right _ _))
  have hc_eq_d (u v : V) (huv : x u v ≠ 0) : c u v = d u v := by
    have hle : m u v ≤ d u v := by
      have h := hm_edge (u, v)
      simpa [p, huv] using h
    exact max_eq_left hle
  have hobj_cx : objective c x = objective d x := by
    unfold objective
    congr 1
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    by_cases huv : x u v = 0
    · simp [huv]
    · rw [hc_eq_d u v huv]
  have hobj_d (z : V → V → ℝ) (hz : ∀ u v, z u v = z v u) :
      objective d z = ∑ S ∈ L, w S * cutWeight z S := by
    calc
      objective d z = ∑ S ∈ L, objective (fun u v => w S * CutObjectives.delta S u v) z :=
        objective_sum z L (fun S u v => w S * CutObjectives.delta S u v)
      _ = ∑ S ∈ L, w S * objective (CutObjectives.delta S) z :=
        sum_congr rfl fun S _ => objective_mul z (CutObjectives.delta S) (w S)
      _ = ∑ S ∈ L, w S * cutWeight z S :=
        sum_congr rfl fun S _ => by rw [objective_delta hz]
  have hobj_dx : objective d x = ∑ S ∈ L, 2 * w S := by
    rw [hobj_d x hx.symm]
    refine sum_congr rfl fun S hS => ?_
    rw [(hl S hS).2.2]
    ring
  have hmin (z : V → V → ℝ) (hz : SubtourFeasible z) :
      objective c x ≤ objective c z := by
    have hdz : objective d x ≤ objective d z := by
      rw [hobj_dx, hobj_d z hz.symm]
      refine sum_le_sum fun S hS => ?_
      have hcut : 2 ≤ cutWeight z S := hz.subtour S (hl S hS).1 (hl S hS).2.1
      have hmul := mul_le_mul_of_nonneg_left hcut (hw S)
      linarith
    have hdc : objective d z ≤ objective c z := by
      unfold objective
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hz.nonneg u v)
    rw [hobj_cx]
    exact hdz.trans hdc
  obtain ⟨l, hl_tour, hl_cost⟩ := hopt c hc_symm hc_diag hc_nonneg hc_tri hmin
  have hbudget : 4 / 3 * objective c x = B := by
    rw [hobj_cx, hobj_dx, mul_sum]
    refine sum_congr rfl fun S _ => by ring
  obtain ⟨s, F, hs_even, hconn, hcomp⟩ := hm_comp l hl_tour
  have htotal : (∑ e ∈ s, p e) + 2 * (∑ e ∈ F, p e) ≤ B := by
    calc
      (∑ e ∈ s, p e) + 2 * (∑ e ∈ F, p e) ≤ pathCost m r l r := hcomp
      _ ≤ pathCost c r l r := pathCost_mono m c (fun u v => le_max_right _ _) r l r
      _ ≤ 4 / 3 * objective c x := hl_cost
      _ = B := hbudget
  have hsupp : ∀ e ∈ s ∪ F, x e.1 e.2 ≠ 0 := by
    intro e he hzero
    have hpe : C ≤ p e := by
      simp only [p, hzero, ne_eq, not_true_eq_false, ↓reduceIte]
      linarith [hd_nonneg e.1 e.2]
    rcases mem_union.mp he with hes | heF
    · have h1 : p e ≤ ∑ e' ∈ s, p e' :=
        single_le_sum (fun e' _ => hp_nonneg e') hes
      have h2 : 0 ≤ ∑ e' ∈ F, p e' := sum_nonneg fun e' _ => hp_nonneg e'
      linarith
    · have h1 : p e ≤ ∑ e' ∈ F, p e' :=
        single_le_sum (fun e' _ => hp_nonneg e') heF
      have h2 : 0 ≤ ∑ e' ∈ s, p e' := sum_nonneg fun e' _ => hp_nonneg e'
      linarith
  refine ⟨s, F, hs_even, hconn, hsupp, ?_⟩
  have hfinal : (∑ e ∈ s, d e.1 e.2) + 2 * (∑ e ∈ F, d e.1 e.2) ≤ B := by
    have h1 : ∑ e ∈ s, d e.1 e.2 ≤ ∑ e ∈ s, p e :=
      sum_le_sum fun e _ => hd_le_p e
    have h2 : ∑ e ∈ F, d e.1 e.2 ≤ ∑ e ∈ F, p e :=
      sum_le_sum fun e _ => hd_le_p e
    linarith
  exact hfinal

#print axioms priced_tight_support

end
end RailBridge.Subdivision
