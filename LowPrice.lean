import PrismPrice
import PrismRank
import SAEquivalence
import PrismAttainment
import PrismAlgorithm

/-!
The odd two-layer prism has a lower column-change price with the same rank gap.
-/

namespace LowPrice

open Finset LiftedSubtour FractionalCuts TSPRealTours StandardSA

/-- A layer change costs one. A column change costs two. -/
def cost {I : Type*} [DecidableEq I] (u v : I × Bool) : ℝ :=
  (if u.2 = v.2 then 0 else 1) + (if u.1 = v.1 then 0 else 2)

theorem cost_self {I : Type*} [DecidableEq I] (u : I × Bool) : cost u u = 0 := by
  simp [cost]

theorem cost_symm {I : Type*} [DecidableEq I] (u v : I × Bool) :
    cost u v = cost v u := by
  simp only [cost, eq_comm (a := u.1), eq_comm (a := u.2)]

theorem cost_pos {I : Type*} [DecidableEq I] {u v : I × Bool} (huv : u ≠ v) :
    0 < cost u v := by
  by_cases hcol : u.1 = v.1
  · have hrow : u.2 ≠ v.2 := fun h => huv (Prod.ext hcol h)
    simp [cost, hcol, hrow]
  · by_cases hrow : u.2 = v.2 <;> norm_num [cost, hcol, hrow]

private theorem indicator_triangle {A : Type*} [DecidableEq A]
    (w : ℝ) (hw : 0 ≤ w) (a b c : A) :
    (if a = c then 0 else w) ≤
      (if a = b then 0 else w) + (if b = c then 0 else w) := by
  by_cases hac : a = c <;> by_cases hab : a = b <;> by_cases hbc : b = c <;>
    simp_all

theorem cost_triangle {I : Type*} [DecidableEq I] (u v w : I × Bool) :
    cost u w ≤ cost u v + cost v w := by
  have hrow := indicator_triangle 1 (by norm_num) u.2 v.2 w.2
  have hcol := indicator_triangle 2 (by norm_num) u.1 v.1 w.1
  unfold cost
  linarith

/-- The lower price is a positive symmetric metric. -/
theorem metric {I : Type*} [DecidableEq I] :
    (∀ u : I × Bool, cost u u = 0) ∧
    (∀ u v : I × Bool, u ≠ v → 0 < cost u v) ∧
    (∀ u v : I × Bool, cost u v = cost v u) ∧
    ∀ u v w : I × Bool, cost u w ≤ cost u v + cost v w :=
  ⟨cost_self, fun _ _ => cost_pos, cost_symm, cost_triangle⟩

section Objective

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem objective_eq (x : I × Bool → I × Bool → ℝ) (hx : feasible 1 x) :
    FractionalCuts.objective cost x =
      3 * (Fintype.card I : ℝ) + PrismPrice.vertGapSum x + PrismPrice.diagSum x := by
  have h := PrismPrice.cost_eq 1 2 x hx
  norm_num at h ⊢
  simpa only [FractionalCuts.objective, cost] using h

private theorem old_objective_eq (x : I × Bool → I × Bool → ℝ) (hx : feasible 1 x) :
    FractionalCuts.objective CombGap.cost x =
      4 * (Fintype.card I : ℝ) + 2 * PrismPrice.vertGapSum x + PrismPrice.diagSum x := by
  have h := PrismPrice.cost_eq 1 3 x hx
  norm_num at h ⊢
  have hlhs : FractionalCuts.objective CombGap.cost x =
      (1 / 2 : ℝ) * ∑ u, ∑ v,
        ((if u.2 = v.2 then 0 else (1 : ℝ)) +
          (if u.1 = v.1 then 0 else (3 : ℝ))) * x u v := by
    unfold FractionalCuts.objective
    congr 1
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases huv : u.1 = v.1 <;> simp [CombGap.cost, huv]
  rw [hlhs, h]

private theorem defects_zero_of_old_optimum
    (x : I × Bool → I × Bool → ℝ) (hx : feasible 1 x)
    (hold : FractionalCuts.objective CombGap.cost x = 4 * (Fintype.card I : ℝ)) :
    PrismPrice.vertGapSum x = 0 ∧ PrismPrice.diagSum x = 0 := by
  have heq := PrismPrice.cost_eq 1 3 x hx
  have hA := PrismPrice.vertGapSum_nonneg x hx
  have hB := PrismPrice.diagSum_nonneg x hx
  have hold' :
      (1 / 2 : ℝ) * ∑ u, ∑ v,
        ((if u.2 = v.2 then 0 else (1 : ℝ)) +
          (if u.1 = v.1 then 0 else (3 : ℝ))) * x u v =
        4 * (Fintype.card I : ℝ) := by
    have hcol (u v : I × Bool) :
        (if u.1 = v.1 then 0 else (3 : ℝ)) =
          3 * (if u.1 = v.1 then 0 else 1) := by
      by_cases huv : u.1 = v.1 <;> simp [huv]
    simp_rw [hcol]
    simpa only [FractionalCuts.objective, CombGap.cost] using hold
  rw [hold'] at heq
  constructor <;> nlinarith

private theorem low_of_old_optimum
    (x : I × Bool → I × Bool → ℝ) (hx : feasible 1 x)
    (hold : FractionalCuts.objective CombGap.cost x = 4 * (Fintype.card I : ℝ)) :
    FractionalCuts.objective cost x = 3 * (Fintype.card I : ℝ) := by
  obtain ⟨hA, hB⟩ := defects_zero_of_old_optimum x hx hold
  rw [objective_eq x hx, hA, hB, add_zero, add_zero]

end Objective

local instance cityOrder (p : ℕ) : LinearOrder (Fin p × Bool) :=
  PrismAlgorithm.cityOrder p

/-- Below the odd-set threshold, the standard relaxation has value `3p`. -/
theorem standard_optimum (k : ℕ) (hk : 1 ≤ k) (t : ℕ) (ht : t < k) :
    let p := 2 * k + 1
    (∀ y : Finset (Edge (Fin p × Bool)) → ℝ, Feasible t y →
      3 * (p : ℝ) ≤ StandardSA.objective cost (projection y)) ∧
    ∃ y : Finset (Edge (Fin p × Bool)) → ℝ,
      Feasible t y ∧ StandardSA.objective cost (projection y) = 3 * (p : ℝ) := by
  intro p
  have hodd : Odd (Fintype.card (Fin p)) := ⟨k, by simp [p]⟩
  have hcard : 3 ≤ Fintype.card (Fin p) := by simp [p]; omega
  have hlower (y : Finset (Edge (Fin p × Bool)) → ℝ) (hy : Feasible t y) :
      3 * (p : ℝ) ≤ StandardSA.objective cost (projection y) := by
    let m := SALifting.orderedMoment y
    have hm : Signed t m := SALifting.to_signed hy
    have hx : feasible 1 (fun u v => m {(u, v)}) := hm.base
    have hA := PrismPrice.vertGapSum_nonneg (fun u v => m {(u, v)}) hx
    have hB := PrismPrice.diagSum_nonneg (fun u v => m {(u, v)}) hx
    have heq := objective_eq (fun u v => m {(u, v)}) hx
    have hproj : (fun u v => m {(u, v)}) = projection y := by
      funext u v
      exact SALifting.projection_orderedMoment y u v
    rw [hproj] at heq hA hB
    have heq' : StandardSA.objective cost (projection y) =
        3 * (Fintype.card (Fin p) : ℝ) + PrismPrice.vertGapSum (projection y) +
          PrismPrice.diagSum (projection y) := by
      simpa only [StandardSA.objective, FractionalCuts.objective] using heq
    rw [heq']
    simp only [Fintype.card_fin]
    linarith
  refine ⟨hlower, ?_⟩
  have hlevels := PrismRank.levels hodd hcard t
  obtain ⟨m, hm, hmold⟩ := hlevels.2.1.mpr (by simp [p]; omega)
  let x : Fin p × Bool → Fin p × Bool → ℝ := fun u v => m {(u, v)}
  have hx : feasible 1 x := hm.base
  have hlow : FractionalCuts.objective cost x = 3 * (p : ℝ) := by
    have h := low_of_old_optimum x hx (by
      simpa only [x, Fintype.card_fin] using hmold)
    simpa only [Fintype.card_fin] using h
  let y := ofOrdered t m
  have hy : Feasible t y := of_signed hm
  refine ⟨y, hy, ?_⟩
  rw [objective_ofOrdered hm]
  simpa only [StandardSA.objective, FractionalCuts.objective, x] using hlow

/-- The alternating tour attains the minimum cost `3p + 1`. -/
theorem tour_optimum (k : ℕ) (hk : 1 ≤ k) :
    let p := 2 * k + 1
    let r : Fin p × Bool := (0, false)
    let l := PrismAlgorithm.tour (2 * k)
    IsTour r l ∧ pathCost cost r l r = 3 * (p : ℝ) + 1 ∧
      ∀ (a : Fin p × Bool) (s : List (Fin p × Bool)),
        IsTour a s → pathCost cost r l r ≤ pathCost cost a s a := by
  intro p r l
  obtain ⟨htour, hold, _⟩ := PrismAlgorithm.tour_spec k hk
  have hcity : 3 ≤ Fintype.card (Fin p × Bool) := by simp [p]; omega
  obtain ⟨x, hbin, hsigned, _, hobj⟩ :=
    TourMoments.exists_signed_tour_point hcity htour
  have hsingle (u v : Fin p × Bool) : TourMoments.moment x {(u, v)} = x u v := by
    simpa using TourMoments.moment_insert_one hbin
      (∅ : Finset ((Fin p × Bool) × (Fin p × Bool))) u v
  have hx : feasible 1 x := by
    have hp := (hsigned 0).base
    simpa only [hsingle] using hp
  have holdObj : FractionalCuts.objective CombGap.cost x = 4 * (p : ℝ) + 1 := by
    exact (hobj CombGap.cost CombGap.symm).trans hold
  have hformula := old_objective_eq x hx
  have hA0 : PrismPrice.vertGapSum x = 0 := by
    have hA := PrismPrice.vertGapSum_nonneg x hx
    have hB := PrismPrice.diagSum_nonneg x hx
    have hAlt : PrismPrice.vertGapSum x < 1 := by
      rw [holdObj] at hformula
      simp only [Fintype.card_fin] at hformula
      nlinarith
    have hvert (i : Fin p) : x (i, true) (i, false) = 1 := by
      rcases hbin (i, true) (i, false) with hzero | hone
      · have hterm : (1 : ℝ) ≤ PrismPrice.vertGapSum x := by
          unfold PrismPrice.vertGapSum
          calc
            (1 : ℝ) = 1 - x (i, true) (i, false) := by rw [hzero]; norm_num
            _ ≤ ∑ j : Fin p, (1 - x (j, true) (j, false)) := by
              apply Finset.single_le_sum (s := (univ : Finset (Fin p)))
                (f := fun j => 1 - x (j, true) (j, false))
              · intro j _
                exact sub_nonneg.mpr (hx.le_q (j, true) (j, false))
              · exact mem_univ i
        linarith
      · exact hone
    unfold PrismPrice.vertGapSum
    simp_rw [hvert]
    simp
  have hB1 : PrismPrice.diagSum x = 1 := by
    rw [holdObj, hA0] at hformula
    simp only [Fintype.card_fin] at hformula
    linarith
  have hlowObj : FractionalCuts.objective cost x = 3 * (p : ℝ) + 1 := by
    rw [objective_eq x hx, hA0, hB1]
    simp only [Fintype.card_fin]
    ring
  have hpath : pathCost cost r l r = 3 * (p : ℝ) + 1 := by
    rw [← hlowObj]
    exact (hobj cost cost_symm).symm
  refine ⟨htour, hpath, ?_⟩
  intro a s hs
  have hotherCity : 3 ≤ Fintype.card (Fin p × Bool) := hcity
  obtain ⟨z, hzbin, hzs, _, hzobj⟩ :=
    TourMoments.exists_signed_tour_point hotherCity hs
  have hzsingle (u v : Fin p × Bool) : TourMoments.moment z {(u, v)} = z u v := by
    simpa using TourMoments.moment_insert_one hzbin
      (∅ : Finset ((Fin p × Bool) × (Fin p × Bool))) u v
  have hge := PrismPrice.cost_ge (TourMoments.moment z) k 1 2
    (by simp [p]) (by simp [TourMoments.moment])
    (fun S N hbudget => (hzs (2 * k)).tests S N hbudget)
    (by norm_num) (by norm_num)
  have hge' : 3 * (p : ℝ) + 1 ≤ FractionalCuts.objective cost z := by
    simp only [PrismPrice.baseProj, hzsingle, Fintype.card_fin] at hge
    norm_num at hge
    simpa only [FractionalCuts.objective, cost] using hge
  rw [hpath]
  exact hge'.trans_eq (hzobj cost cost_symm)

/-- The exact multiplicative gap is `1 + 1 / (3p)`. -/
theorem ratio (k : ℕ) (hk : 1 ≤ k) :
    let p := 2 * k + 1
    (3 * (p : ℝ) + 1) / (3 * (p : ℝ)) = 1 + 1 / (3 * (p : ℝ)) := by
  intro p
  have hp : (3 : ℝ) * p ≠ 0 := by positivity
  field_simp

/-- Seven column pairs give fourteen cities, value `21` at level two, and tour value `22`. -/
theorem seven_two :
    Fintype.card (Fin 7 × Bool) = 14 ∧
    (∀ y : Finset (Edge (Fin 7 × Bool)) → ℝ, Feasible 2 y →
      21 ≤ StandardSA.objective cost (projection y)) ∧
    (∃ y : Finset (Edge (Fin 7 × Bool)) → ℝ,
      Feasible 2 y ∧ StandardSA.objective cost (projection y) = 21) ∧
    IsTour (0, false) (PrismAlgorithm.tour 6) ∧
    pathCost cost (0, false) (PrismAlgorithm.tour 6) (0, false) = 22 ∧
    ∀ (a : Fin 7 × Bool) (s : List (Fin 7 × Bool)), IsTour a s →
      pathCost cost (0, false) (PrismAlgorithm.tour 6) (0, false) ≤ pathCost cost a s a := by
  have hs := standard_optimum 3 (by omega) 2 (by omega)
  have ht := tour_optimum 3 (by omega)
  norm_num at hs ht ⊢
  exact ⟨hs.1, hs.2, ht⟩

#print axioms metric
#print axioms standard_optimum
#print axioms tour_optimum
#print axioms ratio
#print axioms seven_two

end LowPrice
