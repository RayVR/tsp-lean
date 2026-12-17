import PrismDefect

/-!
Sharp lower bound on the odd-prism cost for signed feasible lifts.
-/

namespace PrismPrice

open LiteralLifting LiftedSubtour PrismSigned PrismDefect

section Definitions

/-- Base projection `m {(u, v)}` on the two-layer prism `P I`. -/
def baseProj {I : Type*} (m : Finset (P I × P I) → ℝ) (u v : P I) : ℝ :=
  m {(u, v)}

/-- Sum of vertical gaps on `I`. -/
def vertGapSum {I : Type*} [Fintype I] (x : P I → P I → ℝ) : ℝ :=
  ∑ i : I, (1 - x (i, true) (i, false))

/-- Sum of diagonal weights from layer `true` to layer `false`. -/
def diagSum {I : Type*} [Fintype I] [DecidableEq I] (x : P I → P I → ℝ) : ℝ :=
  ∑ i : I, ∑ j ∈ Finset.univ.erase i, x (i, true) (j, false)

end Definitions

section Helpers

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
private theorem sum_prism_layers (f : P I → ℝ) :
    ∑ u : P I, f u = (∑ i : I, f (i, true)) + ∑ i : I, f (i, false) := by
  rw [Fintype.sum_prod_type_right, Fintype.sum_bool]

private theorem sum_layer_cost (x : P I → P I → ℝ) (hx : feasible 1 x) :
    (1 / 2 : ℝ) * ∑ u : P I, ∑ v : P I, (if u.2 = v.2 then 0 else (1 : ℝ)) * x u v =
      (Fintype.card I : ℝ) - vertGapSum x + diagSum x := by
  have houter :
      ∑ u : P I, ∑ v : P I, (if u.2 = v.2 then 0 else (1 : ℝ)) * x u v =
        (∑ i : I, ∑ j : I, x (i, true) (j, false)) +
          ∑ i : I, ∑ j : I, x (i, false) (j, true) := by
    rw [sum_prism_layers]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [sum_prism_layers]
      simp
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [sum_prism_layers]
      simp
  have hsymm :
      ∑ i : I, ∑ j : I, x (i, false) (j, true) =
        ∑ i : I, ∑ j : I, x (i, true) (j, false) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    exact hx.symm (j, false) (i, true)
  have hhalf :
      (1 / 2 : ℝ) * ∑ u : P I, ∑ v : P I, (if u.2 = v.2 then 0 else (1 : ℝ)) * x u v =
        ∑ i : I, ∑ j : I, x (i, true) (j, false) := by
    rw [houter, hsymm, ← two_mul, ← mul_assoc, one_div_mul_cancel two_ne_zero, one_mul]
  have hsplit :
      ∑ i : I, ∑ j : I, x (i, true) (j, false) =
        (∑ i : I, x (i, true) (i, false)) + diagSum x := by
    have hinner : ∀ i : I,
        ∑ j : I, x (i, true) (j, false) =
          x (i, true) (i, false) + ∑ j ∈ Finset.univ.erase i, x (i, true) (j, false) :=
      fun i =>
        (Finset.add_sum_erase Finset.univ (fun j => x (i, true) (j, false))
          (Finset.mem_univ i)).symm
    rw [Finset.sum_congr rfl fun i _ => hinner i, Finset.sum_add_distrib]
    rfl
  have hgap :
      ∑ i : I, x (i, true) (i, false) = (Fintype.card I : ℝ) - vertGapSum x := by
    have hv : vertGapSum x = (Fintype.card I : ℝ) - ∑ i : I, x (i, true) (i, false) := by
      unfold vertGapSum
      rw [Finset.sum_sub_distrib]
      simp
    rw [hv, sub_sub_cancel]
  rw [hhalf, hsplit, hgap]

private theorem sum_base_cost (x : P I → P I → ℝ) (hx : feasible 1 x) :
    (1 / 2 : ℝ) * ∑ u : P I, ∑ v : P I, (if u.1 = v.1 then 0 else (1 : ℝ)) * x u v =
      (Fintype.card I : ℝ) + vertGapSum x := by
  have hrow : ∀ u : P I,
      ∑ v : P I, (if u.1 = v.1 then 0 else (1 : ℝ)) * x u v =
        2 - x (u.1, true) (u.1, false) := by
    intro u
    have hpart :
        ∑ v : P I, (if u.1 = v.1 then 0 else (1 : ℝ)) * x u v +
          ∑ v : P I, (if u.1 = v.1 then (1 : ℝ) else 0) * x u v = 2 := by
      rw [← Finset.sum_add_distrib]
      have hcongr :
          ∑ v : P I,
            ((if u.1 = v.1 then 0 else (1 : ℝ)) * x u v +
              (if u.1 = v.1 then (1 : ℝ) else 0) * x u v) =
          ∑ v : P I, x u v := by
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases h : u.1 = v.1 <;> simp [h]
      rw [hcongr]
      simpa using hx.row_sum u
    have hsame :
        ∑ v : P I, (if u.1 = v.1 then (1 : ℝ) else 0) * x u v =
          x (u.1, true) (u.1, false) := by
      rw [sum_prism_layers]
      have ht :
          ∑ j : I, (if u.1 = j then (1 : ℝ) else 0) * x u (j, true) = x u (u.1, true) := by
        rw [Finset.sum_eq_single u.1]
        · simp
        · intro j _ hne
          simp [hne.symm]
        · intro h
          exact absurd (Finset.mem_univ u.1) h
      have hf :
          ∑ j : I, (if u.1 = j then (1 : ℝ) else 0) * x u (j, false) = x u (u.1, false) := by
        rw [Finset.sum_eq_single u.1]
        · simp
        · intro j _ hne
          simp [hne.symm]
        · intro h
          exact absurd (Finset.mem_univ u.1) h
      rw [ht, hf]
      rcases u with ⟨i, b⟩
      cases b
      · rw [hx.diag (i, false), add_zero, hx.symm (i, false) (i, true)]
      · rw [hx.diag (i, true), zero_add]
    rw [hsame] at hpart
    exact eq_sub_of_add_eq hpart
  have houter :
      ∑ u : P I, ∑ v : P I, (if u.1 = v.1 then 0 else (1 : ℝ)) * x u v =
        2 * ∑ i : I, (2 - x (i, true) (i, false)) := by
    rw [Finset.sum_congr rfl fun u _ => hrow u, sum_prism_layers, ← two_mul]
  have hhalf :
      (1 / 2 : ℝ) * ∑ u : P I, ∑ v : P I, (if u.1 = v.1 then 0 else (1 : ℝ)) * x u v =
        ∑ i : I, (2 - x (i, true) (i, false)) := by
    rw [houter, ← mul_assoc, one_div_mul_cancel two_ne_zero, one_mul]
  have hsum :
      ∑ i : I, (2 - x (i, true) (i, false)) = (Fintype.card I : ℝ) + vertGapSum x := by
    have hterm : ∀ i : I,
        (2 : ℝ) - x (i, true) (i, false) = 1 + (1 - x (i, true) (i, false)) := by
      intro i
      rw [← add_sub_assoc, one_add_one_eq_two]
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib]
    simp [vertGapSum]
  rw [hhalf, hsum]

end Helpers

section Main

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The cost at scale `1` depends on the vertical gaps and diagonal weights. -/
theorem cost_eq (α β : ℝ) (x : P I → P I → ℝ) (hx : feasible 1 x) :
    (1 / 2 : ℝ) * ∑ u : P I, ∑ v : P I,
      ((if u.2 = v.2 then 0 else α) + (if u.1 = v.1 then 0 else β)) * x u v =
    (α + β) * (Fintype.card I : ℝ) + (β - α) * vertGapSum x + α * diagSum x := by
  have hsplit :
      ∑ u : P I, ∑ v : P I,
        ((if u.2 = v.2 then 0 else α) + (if u.1 = v.1 then 0 else β)) * x u v =
      α * (∑ u : P I, ∑ v : P I, (if u.2 = v.2 then 0 else (1 : ℝ)) * x u v) +
        β * (∑ u : P I, ∑ v : P I, (if u.1 = v.1 then 0 else (1 : ℝ)) * x u v) := by
    have hinner : ∀ u : P I,
        ∑ v : P I,
          ((if u.2 = v.2 then 0 else α) + (if u.1 = v.1 then 0 else β)) * x u v =
        α * (∑ v : P I, (if u.2 = v.2 then 0 else (1 : ℝ)) * x u v) +
          β * (∑ v : P I, (if u.1 = v.1 then 0 else (1 : ℝ)) * x u v) := by
      intro u
      have hterm : ∀ v : P I,
          ((if u.2 = v.2 then 0 else α) + (if u.1 = v.1 then 0 else β)) * x u v =
            α * ((if u.2 = v.2 then 0 else (1 : ℝ)) * x u v) +
              β * ((if u.1 = v.1 then 0 else (1 : ℝ)) * x u v) := by
        intro v
        by_cases h2 : u.2 = v.2 <;> by_cases h1 : u.1 = v.1 <;> simp [h2, h1, add_mul]
      rw [Finset.sum_congr rfl fun v _ => hterm v, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun u _ => hinner u, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsplit, mul_add, mul_left_comm (1 / 2 : ℝ) α, mul_left_comm (1 / 2 : ℝ) β,
    sum_layer_cost x hx, sum_base_cost x hx]
  set c : ℝ := (Fintype.card I : ℝ)
  set A : ℝ := vertGapSum x
  set B : ℝ := diagSum x
  rw [mul_add, mul_sub, mul_add, add_mul, sub_mul, sub_eq_add_neg, sub_eq_add_neg]
  rw [add_right_comm (α * c + -(α * A)) (α * B) (β * c + β * A),
    add_assoc (α * c) (-(α * A)) (β * c + β * A),
    add_left_comm (-(α * A)) (β * c) (β * A),
    ← add_assoc (α * c) (β * c),
    add_comm (-(α * A)) (β * A)]

omit [DecidableEq I] in
/-- The vertical gap sum `vertGapSum x` is `0` or more. -/
theorem vertGapSum_nonneg (x : P I → P I → ℝ) (hx : feasible 1 x) :
    0 ≤ vertGapSum x :=
  Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hx.le_q (i, true) (i, false))

/-- The diagonal sum `diagSum x` is `0` or more. -/
theorem diagSum_nonneg (x : P I → P I → ℝ) (hx : feasible 1 x) :
    0 ≤ diagSum x :=
  Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => hx.nonneg_x (i, true) (j, false)

/-- When `m ∅ = 1`, the base projection of a signed feasible lift obeys `feasible 1`. -/
theorem baseProj_feasible
    (m : Finset (P I × P I) → ℝ) (d : ℕ)
    (hm0 : m ∅ = 1)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ 2 * d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N)) :
    feasible 1 (baseProj m) := by
  have h0 := hfeas ∅ [] (by simp)
  simpa [eval, baseProj, hm0] using h0

/-- On an odd prism, each signed feasible lift of budget `2 * d` obeys the cost bound. -/
theorem cost_ge
    (m : Finset (P I × P I) → ℝ) (d : ℕ) (α β : ℝ)
    (hcard : Fintype.card I = 2 * d + 1)
    (hm0 : m ∅ = 1)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ 2 * d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    (hα : 0 ≤ α) (hαβ : 2 * α ≤ β) :
    (α + β) * (Fintype.card I : ℝ) + α ≤
      (1 / 2 : ℝ) * ∑ u : P I, ∑ v : P I,
        ((if u.2 = v.2 then 0 else α) + (if u.1 = v.1 then 0 else β)) * baseProj m u v := by
  have hx : feasible 1 (baseProj m) := baseProj_feasible m d hm0 hfeas
  have hdef : (1 : ℝ) ≤ vertGapSum (baseProj m) + diagSum (baseProj m) := by
    have hd := PrismDefect.defect_ge_one m d true hcard hm0 hfeas
    simpa [vertGapSum, diagSum, baseProj, Finset.sum_add_distrib] using hd
  have hA : 0 ≤ vertGapSum (baseProj m) := vertGapSum_nonneg (baseProj m) hx
  have hα_mul : α ≤ α * (vertGapSum (baseProj m) + diagSum (baseProj m)) := by
    simpa [mul_one] using mul_le_mul_of_nonneg_left hdef hα
  have hgap : 0 ≤ (β - 2 * α) * vertGapSum (baseProj m) :=
    mul_nonneg (sub_nonneg.mpr hαβ) hA
  have hrearr :
      (β - α) * vertGapSum (baseProj m) + α * diagSum (baseProj m) =
        (β - 2 * α) * vertGapSum (baseProj m) +
          α * (vertGapSum (baseProj m) + diagSum (baseProj m)) := by
    set A : ℝ := vertGapSum (baseProj m)
    set B : ℝ := diagSum (baseProj m)
    rw [sub_mul, sub_mul, two_mul, add_mul, mul_add, sub_add_eq_sub_sub,
      ← add_assoc, sub_add_cancel]
  have hextra : α ≤ (β - α) * vertGapSum (baseProj m) + α * diagSum (baseProj m) := by
    rw [hrearr]
    simpa [zero_add] using add_le_add hgap hα_mul
  rw [cost_eq α β (baseProj m) hx, add_assoc]
  exact add_le_add_left hextra ((α + β) * (Fintype.card I : ℝ))

/-- For `α = 1` and `β = 3`, each signed feasible lift of budget `2 * d` has a cost of `4 * Fintype.card I + 1` or more. -/
theorem objective_ge
    (m : Finset (P I × P I) → ℝ) (d : ℕ)
    (hcard : Fintype.card I = 2 * d + 1)
    (hm0 : m ∅ = 1)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ 2 * d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N)) :
    4 * (Fintype.card I : ℝ) + 1 ≤
      (1 / 2 : ℝ) * ∑ u : P I, ∑ v : P I,
        ((if u.2 = v.2 then 0 else 1 : ℝ) + 3 * (if u.1 = v.1 then 0 else 1 : ℝ)) * m {(u, v)} := by
  have hα : (0 : ℝ) ≤ 1 := zero_le_one
  have hαβ : (2 : ℝ) * 1 ≤ 3 := by
    rw [mul_one]
    exact_mod_cast (show (2 : ℕ) ≤ 3 by decide)
  have hmain := cost_ge m d 1 3 hcard hm0 hfeas hα hαβ
  have h4 : (1 : ℝ) + 3 = 4 := by
    exact_mod_cast (show (1 : ℕ) + 3 = 4 by rfl)
  have hcongr :
      ∑ u : P I, ∑ v : P I,
        ((if u.2 = v.2 then 0 else (1 : ℝ)) + (if u.1 = v.1 then 0 else (3 : ℝ))) * baseProj m u v =
      ∑ u : P I, ∑ v : P I,
        ((if u.2 = v.2 then 0 else 1 : ℝ) + 3 * (if u.1 = v.1 then 0 else 1 : ℝ)) * m {(u, v)} := by
    refine Finset.sum_congr rfl fun u _ => ?_
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h1 : u.1 = v.1 <;> simp [h1, baseProj]
  rw [h4, hcongr] at hmain
  exact hmain

#print axioms cost_eq
#print axioms vertGapSum_nonneg
#print axioms diagSum_nonneg
#print axioms baseProj_feasible
#print axioms cost_ge
#print axioms objective_ge

end Main

end PrismPrice
