import HalfStrength
import DominoComb
import RelabelPoint
import ValidClosure
import PrismBounds

namespace HalfCuts

open Finset FractionalCuts TSPRealTours

private def columnCost {p : ℕ} (u v : Fin p × Bool) : ℝ :=
  if u.1 = v.1 then 0 else 1

private theorem column_delta_sum {p : ℕ} (u v : Fin p × Bool) :
    (∑ i : Fin p, CutObjectives.delta (CombGap.column i) u v) =
      2 * columnCost u v := by
  rw [show (∑ i : Fin p, CutObjectives.delta (CombGap.column i) u v) =
    (if u.1 = v.1 then 0 else 2) from CutObjectives.fiber_delta_sum Prod.fst u v]
  by_cases h : u.1 = v.1 <;> simp [h,columnCost]

private theorem column_cost_value
    {p : ℕ} {x : Fin p × Bool → Fin p × Bool → ℝ}
    (hs : ∀ u v, x u v = x v u) :
    objective columnCost x =
      (1 / 2) * ∑ i : Fin p, cutWeight x (CombGap.column i) := by
  have hsum := CutObjectives.objective_sum x univ
      (fun i => CutObjectives.delta (CombGap.column i))
  simp only [mem_univ, sum_const_zero, implies_true] at hsum
  rw [show (fun u v => ∑ i ∈ (univ : Finset (Fin p)),
      CutObjectives.delta (CombGap.column i) u v) =
      fun u v => 2 * columnCost u v by
    funext u v
    simpa using column_delta_sum u v] at hsum
  simp_rw [CutObjectives.objective_delta hs] at hsum
  rw [CutObjectives.objective_mul] at hsum
  linarith

private theorem combGap_cost_add {p : ℕ} :
    (CombGap.cost : Fin p × Bool → Fin p × Bool → ℝ) =
      fun u v => sharpCost u v + columnCost u v := by
  funext u v
  by_cases h : u.1 = v.1 <;> by_cases hb : u.2 = v.2 <;>
    simp [CombGap.cost, sharpCost, columnCost, h, hb] <;> norm_num

private theorem combFeasible_of_half
    {p : ℕ} (hp : 3 ≤ p)
    {x : Fin p × Bool → Fin p × Bool → ℝ} (hx : Feasible x) :
    CombFeasible p x := by
  have hn : 3 ≤ Fintype.card (Fin p × Bool) := by simp; omega
  have h3 := (hx.domino hn).combs
  refine ⟨h3.1, ?_⟩
  intro H teeth hcard hodd hsize hd ht
  exact h3.2 H teeth hcard hodd (le_trans hp hsize) hd ht

private theorem canonical_lower
    {p : ℕ} (hp : 3 ≤ p) (hodd : Odd p)
    {x : Fin p × Bool → Fin p × Bool → ℝ} (hx : Feasible x) :
    4 * (p : ℝ) + 1 ≤ objective CombGap.cost x := by
  letI : Nontrivial (Fin p) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hsharp : 3 * (p : ℝ) + 1 ≤ objective sharpCost x :=
    comb_lower hp hodd (combFeasible_of_half hp hx)
  have hcols : 2 * (p : ℝ) ≤
      ∑ i : Fin p, cutWeight x (CombGap.column i) := by
    calc
      2 * (p : ℝ) = ∑ _i : Fin p, (2 : ℝ) := by simp; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        hx.1.subtour (CombGap.column i) (CombGap.column_proper i).1
          (CombGap.column_proper i).2
  have hcolumn := column_cost_value hx.1.symm
  rw [combGap_cost_add, CutObjectives.objective_add]
  linarith

/-- Half cuts and all rank-one cuts have the same optimum on each odd prism. -/
theorem prism_closure_optimum
    {n p : ℕ} (hp : 3 ≤ p) (hodd : Odd p)
    (e : Fin n ≃ Fin p × Bool) :
    let c := fun u v => (PrismBounds.matrix e u v : ℝ)
    IsLeast {v : ℝ | ∃ x, Feasible x ∧ objective c x = v} (4 * (p : ℝ) + 1) ∧
    IsLeast {v : ℝ | ∃ x, FirstClosure x ∧ objective c x = v} (4 * (p : ℝ) + 1) := by
  intro c
  have hc : c = fun u v => CombGap.cost (e u) (e v) := by
    funext u v
    exact PrismBounds.charge e u v
  have hn : 3 ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_congr e]
    simp
    omega
  obtain ⟨r,l,ht,hcost⟩ := PrismAttainment.exists_tour_at_bound (I := Fin p)
    (by simpa using hodd) (by simpa using hp)
  obtain ⟨w,hw,hp'⟩ := tour_relabel e CombGap.cost r (4 * (p : ℝ) + 1)
    ⟨l,ht,by simpa using hcost⟩
  obtain ⟨x,hx,hobj⟩ := tour_closure hn hw
  have value : objective c x = 4 * (p : ℝ) + 1 := by
    rw [hc,hobj _ (fun _ _ => CombGap.symm _ _)]
    exact hp'
  have weaker {y : Fin n → Fin n → ℝ} (hy : FirstClosure y) : Feasible y :=
    (rounded_iff hy.1).2 (hy.denominator (by decide))
  have lower {y : Fin n → Fin n → ℝ} (hy : Feasible y) :
      4 * (p : ℝ) + 1 ≤ objective c y := by
    have h := canonical_lower hp hodd (feasible_relabel e.symm hy)
    rw [← objective_relabel e] at h
    simpa only [hc,e.symm_apply_apply] using h
  refine ⟨⟨⟨x,weaker hx,value⟩,?_⟩,⟨x,hx,value⟩,?_⟩
  · rintro _ ⟨_,hy,rfl⟩
    exact lower hy
  · rintro _ ⟨_,hy,rfl⟩
    exact lower (weaker hy)

theorem prism_simultaneous_closure
    (d : ℕ) (hd : 1 ≤ d)
    (e : Fin (24 * d + 30) ≃ Fin (2 * (6 * d + 7) + 1) × Bool) :
    let n := 24 * d + 30
    let k := 6 * d + 7
    let p := 2 * k + 1
    let b : ℝ := 4 * p
    let c := fun u v => (PrismBounds.matrix e u v : ℝ)
    IsLeast
        {v : ℝ | ∃ x : Fin n → Fin n → ℝ,
          Feasible x ∧ objective c x = v} (b + 1) ∧
      IsLeast
        {v : ℝ | ∃ x : Fin n → Fin n → ℝ,
          FirstClosure x ∧ objective c x = v} (b + 1) ∧
      (∀ t, t < k → ∃ y, StandardSA.Feasible t y ∧
        StandardSA.objective c (StandardSA.projection y) = b) ∧
      ∀ r, 1 ≤ r → r ≤ d + 1 → ∃ y, StandardSOS.Feasible r y ∧
        StandardSA.objective c (StandardSA.projection y) = b := by
  dsimp
  have hsim := PrismBounds.simultaneous d hd e
  rcases hsim with ⟨_, _, _, _, _, _, _, _, _, _, hsa, hsos⟩
  have hp : 3 ≤ 2 * (6 * d + 7) + 1 := by omega
  have hodd : Odd (2 * (6 * d + 7) + 1) := odd_two_mul_add_one _
  obtain ⟨hh,hf⟩ := prism_closure_optimum hp hodd e
  refine ⟨by simpa using hh,by simpa using hf,?_,?_⟩
  · intro t ht
    exact (hsa t).2.mpr ht
  · intro r hr hrd
    exact (hsos r hr hrd).2

#print axioms prism_closure_optimum
#print axioms prism_simultaneous_closure

end HalfCuts
