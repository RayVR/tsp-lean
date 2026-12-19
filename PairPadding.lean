import PairCutReduction
import PairTransportBound
import Mathlib.Data.Fintype.Sum

open scoped BigOperators

/-!
# Dummy-twin lift for a partial matching

This file lifts a subtour-feasible table `x` on `(A × Bool) ⊕ B` to `(A ⊕ B) × Bool`.
Each actual pair in `A` keeps its original weights.
Each singleton in `B` splits into two dummy twins with rung weight `1` and zero internal distance.
Edges between `A` and `B` split by `1 / 2` for each twin, and different `B`-`B` edges split by `1 / 4`.

For each cut, a split singleton pair gives weight `2` or more by twin symmetry of external edges.
A cut without split singletons is a preimage along `padProj` and uses `PairMeanCost.cutWeight_contract`.
This file also gives the padded metric, objective identity, collapsed table, pair imbalances,
credit sum reduction, and zero minimum rung cost when `B` is nonempty.
-/

namespace PairMeanCost

open Finset FractionalCuts

section PaddingDefs

/-- Project padded pairs on `(A ⊕ B) × Bool` back to `(A × Bool) ⊕ B`.
Actual pairs keep their side, and dummy twins collapse to their singleton. -/
def padProj {A B : Type*} : (A ⊕ B) × Bool → (A × Bool) ⊕ B
  | (Sum.inl a, s) => Sum.inl (a, s)
  | (Sum.inr b, _) => Sum.inr b

/-- Choose one representative in `(A ⊕ B) × Bool` for each vertex of `(A × Bool) ⊕ B`. -/
def padLift {A B : Type*} : (A × Bool) ⊕ B → (A ⊕ B) × Bool
  | Sum.inl (a, s) => (Sum.inl a, s)
  | Sum.inr b => (Sum.inr b, false)

/-- `padLift` is a right inverse of `padProj`. -/
theorem padProj_padLift {A B : Type*} (w : (A × Bool) ⊕ B) :
    padProj (padLift w) = w := by
  rcases w with ⟨a, s⟩ | b <;> rfl

/-- `padProj` is surjective. -/
theorem padProj_surjective {A B : Type*} :
    Function.Surjective (padProj (A := A) (B := B)) :=
  fun w => ⟨padLift w, padProj_padLift w⟩

/-- Quotient map from `(A × Bool) ⊕ B` to `A ⊕ B` that contracts each `A` pair. -/
def pairQuot {A B : Type*} : (A × Bool) ⊕ B → A ⊕ B
  | Sum.inl (a, _) => Sum.inl a
  | Sum.inr b => Sum.inr b

/-- `pairQuot` after `padProj` is equal to `Prod.fst`. -/
theorem pairQuot_padProj {A B : Type*} (u : (A ⊕ B) × Bool) :
    pairQuot (padProj u) = u.1 := by
  rcases u with ⟨a | b, s⟩ <;> rfl

/-- Lift a cost table on `(A × Bool) ⊕ B` to `(A ⊕ B) × Bool` along `padProj`.
Dummy twin pairs have zero internal distance when `c` has zero diagonal. -/
def padCost {A B : Type*} (c : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ)
    (u v : (A ⊕ B) × Bool) : ℝ :=
  c (padProj u) (padProj v)

/-- Lift a weight table on `(A × Bool) ⊕ B` to `(A ⊕ B) × Bool`.
Actual `A` pairs keep their weights, `A`-`B` entries split by `1 / 2`,
different `B`-`B` entries split by `1 / 4`, and each singleton rung gets weight `1`. -/
noncomputable def padPoint {A B : Type*} [DecidableEq B]
    (x : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ) :
    (A ⊕ B) × Bool → (A ⊕ B) × Bool → ℝ
  | (Sum.inl a, s), (Sum.inl a', t) => x (Sum.inl (a, s)) (Sum.inl (a', t))
  | (Sum.inl a, s), (Sum.inr b, _) => x (Sum.inl (a, s)) (Sum.inr b) / 2
  | (Sum.inr b, _), (Sum.inl a, s) => x (Sum.inr b) (Sum.inl (a, s)) / 2
  | (Sum.inr b, s), (Sum.inr b', t) =>
      if b = b' then (if s = t then 0 else 1) else x (Sum.inr b) (Sum.inr b') / 4

end PaddingDefs

section CostProperties

/-- If `c` is symmetric, then `padCost c` is symmetric. -/
theorem padCost_symm {A B : Type*} {c : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ}
    (hsym : ∀ u v, c u v = c v u) (u v : (A ⊕ B) × Bool) :
    padCost c u v = padCost c v u :=
  hsym (padProj u) (padProj v)

/-- If `c` has zero diagonal, then `padCost c` has zero diagonal. -/
theorem padCost_diag {A B : Type*} {c : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ}
    (hzero : ∀ u, c u u = 0) (u : (A ⊕ B) × Bool) :
    padCost c u u = 0 :=
  hzero (padProj u)

/-- If `c` obeys the triangle inequality, then `padCost c` obeys the triangle inequality. -/
theorem padCost_triangle {A B : Type*} {c : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ}
    (htri : ∀ u v w, c u w ≤ c u v + c v w) (u v w : (A ⊕ B) × Bool) :
    padCost c u w ≤ padCost c u v + padCost c v w :=
  htri (padProj u) (padProj v) (padProj w)

/-- Actual `A` pairs keep their rung cost in `padCost c`. -/
@[simp]
theorem padCost_rung_inl {A B : Type*} (c : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ) (a : A) :
    padCost c (Sum.inl a, false) (Sum.inl a, true) =
      c (Sum.inl (a, false)) (Sum.inl (a, true)) :=
  rfl

/-- Dummy twin pairs in `B` have zero rung cost when `c` has zero diagonal. -/
theorem padCost_rung_inr {A B : Type*} {c : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ}
    (hzero : ∀ u, c u u = 0) (b : B) :
    padCost c (Sum.inr b, false) (Sum.inr b, true) = 0 :=
  hzero (Sum.inr b)

end CostProperties

section PointProperties

variable {A B : Type*}

/-- Actual `A` entries do not change in `padPoint x`. -/
@[simp]
theorem padPoint_inl_inl [DecidableEq B]
    (x : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ) (a a' : A) (s t : Bool) :
    padPoint x (Sum.inl a, s) (Sum.inl a', t) = x (Sum.inl (a, s)) (Sum.inl (a', t)) :=
  rfl

/-- `A`-to-`B` entries split by `1 / 2` in `padPoint x`. -/
@[simp]
theorem padPoint_inl_inr [DecidableEq B]
    (x : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ) (a : A) (b : B) (s t : Bool) :
    padPoint x (Sum.inl a, s) (Sum.inr b, t) = x (Sum.inl (a, s)) (Sum.inr b) / 2 :=
  rfl

/-- `B`-to-`A` entries split by `1 / 2` in `padPoint x`. -/
@[simp]
theorem padPoint_inr_inl [DecidableEq B]
    (x : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ) (b : B) (a : A) (s t : Bool) :
    padPoint x (Sum.inr b, s) (Sum.inl a, t) = x (Sum.inr b) (Sum.inl (a, t)) / 2 :=
  rfl

/-- Different `B`-`B` entries split by `1 / 4` in `padPoint x`. -/
theorem padPoint_inr_inr_ne [DecidableEq B]
    (x : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ) {b b' : B} (h : b ≠ b') (s t : Bool) :
    padPoint x (Sum.inr b, s) (Sum.inr b', t) = x (Sum.inr b) (Sum.inr b') / 4 := by
  simp [padPoint, h]

/-- Each actual `A` pair keeps its rung weight in `padPoint x`. -/
@[simp]
theorem padPoint_rung_inl [DecidableEq B]
    (x : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ) (a : A) :
    padPoint x (Sum.inl a, false) (Sum.inl a, true) =
      x (Sum.inl (a, false)) (Sum.inl (a, true)) :=
  rfl

/-- Each singleton `B` pair has rung weight `1` in `padPoint x`. -/
@[simp]
theorem padPoint_rung_inr [DecidableEq B]
    (x : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ) (b : B) :
    padPoint x (Sum.inr b, false) (Sum.inr b, true) = 1 := by
  simp [padPoint]

/-- If `x` is symmetric, then `padPoint x` is symmetric. -/
theorem padPoint_symm [DecidableEq B]
    {x : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ}
    (hsym : ∀ u v, x u v = x v u) (u v : (A ⊕ B) × Bool) :
    padPoint x u v = padPoint x v u := by
  rcases u with ⟨a | b, s⟩ <;> rcases v with ⟨a' | b', t⟩
  · exact hsym _ _
  · simp [padPoint, hsym]
  · simp [padPoint, hsym]
  · by_cases h : b = b'
    · subst h
      by_cases hst : s = t
      · subst hst; simp [padPoint]
      · simp [padPoint, hst, Ne.symm hst]
    · simp [padPoint, h, Ne.symm h, hsym]

/-- If `x` has zero diagonal, then `padPoint x` has zero diagonal. -/
theorem padPoint_diag [DecidableEq B]
    {x : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ}
    (hdiag : ∀ u, x u u = 0) (u : (A ⊕ B) × Bool) :
    padPoint x u u = 0 := by
  rcases u with ⟨a | b, s⟩
  · exact hdiag _
  · simp [padPoint]

/-- If `x` is nonnegative, then `padPoint x` is nonnegative. -/
theorem padPoint_nonneg [DecidableEq B]
    {x : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ}
    (hnn : ∀ u v, 0 ≤ x u v) (u v : (A ⊕ B) × Bool) :
    0 ≤ padPoint x u v := by
  rcases u with ⟨a | b, s⟩ <;> rcases v with ⟨a' | b', t⟩
  · exact hnn _ _
  · exact div_nonneg (hnn _ _) (by norm_num)
  · exact div_nonneg (hnn _ _) (by norm_num)
  · simp only [padPoint]
    split_ifs
    · exact le_rfl
    · norm_num
    · exact div_nonneg (hnn _ _) (by norm_num)

/-- Both twins of a singleton `b` have the same edge weight to each external vertex `v`. -/
theorem padPoint_twin_eq [DecidableEq B]
    (x : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ)
    (b : B) (s : Bool) {v : (A ⊕ B) × Bool} (hv : v.1 ≠ Sum.inr b) :
    padPoint x (Sum.inr b, s) v = padPoint x (Sum.inr b, !s) v := by
  rcases v with ⟨a | b', t⟩
  · rfl
  · have hbb' : b ≠ b' := fun h => hv (by simp [h])
    simp [padPoint, hbb']

/-- Each row of `padPoint x` sums to `2` when `x` has zero diagonal and row sums `2`. -/
theorem padPoint_row_sum [Fintype A] [Fintype B] [DecidableEq B]
    {x : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ}
    (hdiag : ∀ w, x w w = 0)
    (hrow : ∀ w, ∑ v, x w v = 2)
    (u : (A ⊕ B) × Bool) :
    ∑ v, padPoint x u v = 2 := by
  rcases u with ⟨a | b, s⟩
  · rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
    have hA : (∑ a' : A, ∑ t : Bool, padPoint x (Sum.inl a, s) (Sum.inl a', t)) =
        ∑ p : A × Bool, x (Sum.inl (a, s)) (Sum.inl p) := by
      rw [Fintype.sum_prod_type]
      rfl
    have hB : (∑ b : B, ∑ t : Bool, padPoint x (Sum.inl a, s) (Sum.inr b, t)) =
        ∑ b : B, x (Sum.inl (a, s)) (Sum.inr b) := by
      refine sum_congr rfl fun b _ => ?_
      simp only [Fintype.sum_bool, padPoint_inl_inr]
      ring
    rw [hA, hB, ← Fintype.sum_sum_type]
    exact hrow (Sum.inl (a, s))
  · rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
    have hA : (∑ a : A, ∑ t : Bool, padPoint x (Sum.inr b, s) (Sum.inl a, t)) =
        (∑ p : A × Bool, x (Sum.inr b) (Sum.inl p)) / 2 := by
      rw [Fintype.sum_prod_type, Finset.sum_div]
      refine sum_congr rfl fun a _ => ?_
      rw [Finset.sum_div]
      rfl
    have hB_inner : ∀ b' : B,
        (∑ t : Bool, padPoint x (Sum.inr b, s) (Sum.inr b', t)) =
          if b = b' then (1 : ℝ) else x (Sum.inr b) (Sum.inr b') / 2 := by
      intro b'
      by_cases hbb' : b = b'
      · subst hbb'
        cases s <;> simp [Fintype.sum_bool, padPoint]
      · simp only [Fintype.sum_bool, padPoint, hbb', ↓reduceIte]
        ring
    have hB : (∑ b' : B, ∑ t : Bool, padPoint x (Sum.inr b, s) (Sum.inr b', t)) =
        1 + (∑ b' : B, x (Sum.inr b) (Sum.inr b')) / 2 := by
      simp_rw [hB_inner]
      rw [← add_sum_erase univ
        (fun b' => if b = b' then (1 : ℝ) else x (Sum.inr b) (Sum.inr b') / 2) (mem_univ b)]
      simp only [↓reduceIte]
      congr 1
      rw [Finset.sum_div, ← add_sum_erase univ
        (fun b' => x (Sum.inr b) (Sum.inr b') / 2) (mem_univ b),
        hdiag (Sum.inr b), zero_div, zero_add]
      refine sum_congr rfl fun b' hb' => ?_
      have hne : b ≠ b' := (mem_erase.mp hb').1.symm
      simp [hne]
    rw [hA, hB]
    have htot := hrow (Sum.inr b)
    rw [Fintype.sum_sum_type] at htot
    linarith

/-- Each vertex of `padPoint x` has degree `2` when `x` has zero diagonal and row sums `2`. -/
theorem padPoint_degree [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {x : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ}
    (hdiag : ∀ w, x w w = 0)
    (hrow : ∀ w, ∑ v, x w v = 2)
    (u : (A ⊕ B) × Bool) :
    degree (padPoint x) u = 2 := by
  rw [degree, cutWeight, crossWeight, sum_singleton]
  have hcompl : ({u} : Finset ((A ⊕ B) × Bool))ᶜ = univ.erase u := by
    ext v
    simp [eq_comm]
  rw [hcompl]
  have hr := padPoint_row_sum hdiag hrow u
  rw [← add_sum_erase univ (padPoint x u) (mem_univ u), padPoint_diag hdiag u, zero_add] at hr
  exact hr

end PointProperties

section ContractionAndSubtour

private lemma filter_padProj_inl {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (a : A) (s : Bool) :
    (univ.filter fun u : (A ⊕ B) × Bool => padProj u = Sum.inl (a, s)) = {(Sum.inl a, s)} := by
  ext ⟨i, t⟩
  cases i <;> simp [padProj]

private lemma filter_padProj_inr {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (b : B) :
    (univ.filter fun u : (A ⊕ B) × Bool => padProj u = Sum.inr b) =
      {(Sum.inr b, false), (Sum.inr b, true)} := by
  ext ⟨i, t⟩
  cases i <;> cases t <;> simp [padProj]

/-- The contraction of `padPoint x` along `padProj` is equal to `x`. -/
theorem contract_padProj_padPoint {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    {x : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ}
    (hdiag : ∀ w, x w w = 0) :
    contract padProj (padPoint x) = x := by
  funext w₁ w₂
  by_cases h : w₁ = w₂
  · subst h
    simp [contract, hdiag]
  · simp only [contract, h, ↓reduceIte]
    rcases w₁ with ⟨a, s⟩ | b <;> rcases w₂ with ⟨a', t⟩ | b'
    · simp [filter_padProj_inl, padPoint]
    · have hne : ((Sum.inr b' : A ⊕ B), false) ≠ (Sum.inr b', true) := by simp
      simp only [filter_padProj_inl, filter_padProj_inr, sum_singleton, sum_pair hne,
        padPoint_inl_inr]
      ring
    · have hne : ((Sum.inr b : A ⊕ B), false) ≠ (Sum.inr b, true) := by simp
      simp only [filter_padProj_inl, filter_padProj_inr, sum_singleton, sum_pair hne,
        padPoint_inr_inl]
      ring
    · have hbb' : b ≠ b' := fun he => h (congrArg Sum.inr he)
      have hne1 : ((Sum.inr b : A ⊕ B), false) ≠ (Sum.inr b, true) := by simp
      have hne2 : ((Sum.inr b' : A ⊕ B), false) ≠ (Sum.inr b', true) := by simp
      simp only [filter_padProj_inr, sum_pair hne1, sum_pair hne2,
        padPoint_inr_inr_ne x hbb']
      ring

/-- Each preimage cut of `padPoint x` along `padProj` has the same weight as the cut in `x`. -/
theorem cutWeight_padPoint_pullback {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    {x : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ}
    (hdiag : ∀ w, x w w = 0) (T : Finset ((A × Bool) ⊕ B)) :
    cutWeight (padPoint x) (univ.filter fun u => padProj u ∈ T) = cutWeight x T := by
  rw [← cutWeight_contract padProj (padPoint x) T, contract_padProj_padPoint hdiag]

private lemma objective_comp_eq_contract {W V : Type*} [Fintype W] [Fintype V] [DecidableEq V]
    (f : W → V) {c : V → V → ℝ} (hczero : ∀ i, c i i = 0) (y : W → W → ℝ) :
    objective (fun u v => c (f u) (f v)) y = objective c (contract f y) := by
  unfold objective
  congr 1
  have hfib (g : W → ℝ) :
      (∑ i : V, ∑ u ∈ univ.filter (fun u => f u = i), g u) = ∑ u : W, g u := by
    simpa using sum_fiberwise_eq_sum_filter univ univ f g
  calc
    ∑ u : W, ∑ v : W, c (f u) (f v) * y u v =
        ∑ i : V, ∑ u ∈ univ.filter (fun u => f u = i),
          ∑ v : W, c (f u) (f v) * y u v := (hfib _).symm
    _ = ∑ i : V, ∑ u ∈ univ.filter (fun u => f u = i),
          ∑ j : V, ∑ v ∈ univ.filter (fun v => f v = j), c i j * y u v := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun u hu => ?_
      have hfu : f u = i := (mem_filter.mp hu).2
      rw [← hfib (fun v => c (f u) (f v) * y u v)]
      refine sum_congr rfl fun j _ => sum_congr rfl fun v hv => ?_
      rw [hfu, (mem_filter.mp hv).2]
    _ = ∑ i : V, ∑ j : V, ∑ u ∈ univ.filter (fun u => f u = i),
          ∑ v ∈ univ.filter (fun v => f v = j), c i j * y u v :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ i : V, ∑ j : V, c i j * contract f y i j := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst hij
        simp [hczero i, contract]
      · simp only [contract, hij, ↓reduceIte, mul_sum]

/-- For zero-diagonal `c` and `x`, `padCost c` and `padPoint x` keep the LP objective value. -/
theorem objective_padCost_padPoint {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    {c x : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ}
    (hczero : ∀ w, c w w = 0)
    (hxdiag : ∀ w, x w w = 0) :
    objective (padCost c) (padPoint x) = objective c x := by
  change objective (fun u v => c (padProj u) (padProj v)) (padPoint x) = objective c x
  rw [objective_comp_eq_contract padProj hczero (padPoint x),
    contract_padProj_padPoint hxdiag]

/-- Each cut that splits one or more singleton pairs has weight `2` or more.
Its rung and twin-symmetric external edges give the full row sum `2`. -/
theorem cutWeight_padPoint_ge_two_of_split {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    {x : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ}
    (hsym : ∀ u v, x u v = x v u)
    (hdiag : ∀ w, x w w = 0)
    (hnn : ∀ u v, 0 ≤ x u v)
    (hrow : ∀ w, ∑ v, x w v = 2)
    {U : Finset ((A ⊕ B) × Bool)} {b : B} {s : Bool}
    (hu₀ : (Sum.inr b, s) ∈ U) (hu₁ : (Sum.inr b, !s) ∉ U) :
    2 ≤ cutWeight (padPoint x) U := by
  let y := padPoint x
  let u₀ : (A ⊕ B) × Bool := (Sum.inr b, s)
  let u₁ : (A ⊕ B) × Bool := (Sum.inr b, !s)
  have hu₁c : u₁ ∈ Uᶜ := mem_compl.mpr hu₁
  have hsplit :
      cutWeight y U =
        (∑ v ∈ Uᶜ, y u₀ v) + ∑ u ∈ U.erase u₀, ∑ v ∈ Uᶜ, y u v := by
    unfold cutWeight crossWeight
    exact (add_sum_erase U (fun u => ∑ v ∈ Uᶜ, y u v) hu₀).symm
  have hext :
      ∑ u ∈ U.erase u₀, y u₀ u ≤ ∑ u ∈ U.erase u₀, ∑ v ∈ Uᶜ, y u v := by
    refine sum_le_sum fun u hu => ?_
    have hne₀ : u ≠ u₀ := (mem_erase.mp hu).1
    have huU : u ∈ U := (mem_erase.mp hu).2
    have hne₁ : u ≠ u₁ := by
      intro h
      rw [h] at huU
      exact hu₁ huU
    have hfst : u.1 ≠ Sum.inr b := by
      rcases u with ⟨i, t⟩
      intro heq
      dsimp only at heq
      subst heq
      cases s <;> cases t <;> simp [u₀, u₁] at hne₀ hne₁
    have htwin : y u₀ u = y u u₁ := by
      calc
        y u₀ u = y u₁ u := padPoint_twin_eq x b s hfst
        _ = y u u₁ := padPoint_symm hsym u₁ u
    rw [htwin]
    exact single_le_sum (fun v _ => padPoint_nonneg hnn u v) hu₁c
  have hdiag0 : y u₀ u₀ = 0 := padPoint_diag hdiag u₀
  have hUsum : ∑ u ∈ U.erase u₀, y u₀ u = ∑ u ∈ U, y u₀ u := by
    rw [← add_sum_erase U (fun u => y u₀ u) hu₀, hdiag0, zero_add]
  have htot : (∑ u ∈ U, y u₀ u) + ∑ v ∈ Uᶜ, y u₀ v = 2 := by
    rw [sum_add_sum_compl U (fun v => y u₀ v)]
    exact padPoint_row_sum hdiag hrow u₀
  change 2 ≤ cutWeight y U
  linarith

/-- A subtour-feasible table on `(A × Bool) ⊕ B` lifts to a subtour-feasible table
on `(A ⊕ B) × Bool`. -/
theorem padPoint_subtourFeasible {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    {x : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ}
    (hx : SubtourFeasible x) :
    SubtourFeasible (padPoint x) := by
  refine ⟨padPoint_symm hx.symm, padPoint_diag hx.diag_zero, padPoint_nonneg hx.nonneg,
    padPoint_degree hx.diag_zero hx.row_sum, ?_⟩
  intro U hUne hUuniv
  by_cases hnosplit : ∀ b : B, (Sum.inr b, false) ∈ U ↔ (Sum.inr b, true) ∈ U
  · let T : Finset ((A × Bool) ⊕ B) := U.image padProj
    have hUeq : U = univ.filter fun u => padProj u ∈ T := by
      ext ⟨i, s⟩
      simp only [mem_filter, mem_univ, true_and, T, mem_image]
      constructor
      · intro h
        exact ⟨(i, s), h, rfl⟩
      · rintro ⟨⟨j, t⟩, hj, heq⟩
        cases i with
        | inl a =>
          cases j with
          | inl a' =>
            simp only [padProj, Sum.inl.injEq, Prod.mk.injEq] at heq
            rcases heq with ⟨rfl, rfl⟩
            exact hj
          | inr b => simp [padProj] at heq
        | inr b =>
          cases j with
          | inl a => simp [padProj] at heq
          | inr b' =>
            simp only [padProj, Sum.inr.injEq] at heq
            rcases heq.symm with rfl
            cases s <;> cases t
            · exact hj
            · exact (hnosplit b).mpr hj
            · exact (hnosplit b).mp hj
            · exact hj
    have hTne : T.Nonempty := hUne.image padProj
    have hTuniv : T ≠ univ := by
      intro hT
      apply hUuniv
      rw [hUeq, hT]
      ext u
      simp
    rw [hUeq, cutWeight_padPoint_pullback hx.diag_zero T]
    exact hx.subtour T hTne hTuniv
  · push_neg at hnosplit
    obtain ⟨b, hb⟩ := hnosplit
    rcases hb with ⟨hf, ht⟩ | ⟨hf, ht⟩
    · exact cutWeight_padPoint_ge_two_of_split hx.symm hx.diag_zero hx.nonneg hx.row_sum
        (b := b) (s := false) hf ht
    · exact cutWeight_padPoint_ge_two_of_split hx.symm hx.diag_zero hx.nonneg hx.row_sum
        (b := b) (s := true) ht hf

end ContractionAndSubtour

section PairMeanAPI

private lemma filter_pairQuot_inl {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (a : A) :
    (univ.filter fun w : (A × Bool) ⊕ B => pairQuot w = Sum.inl a) =
      {Sum.inl (a, false), Sum.inl (a, true)} := by
  ext w
  rcases w with ⟨a', s⟩ | b
  · cases s <;> simp [pairQuot]
  · simp [pairQuot]

private lemma filter_pairQuot_inr {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (b : B) :
    (univ.filter fun w : (A × Bool) ⊕ B => pairQuot w = Sum.inr b) = {Sum.inr b} := by
  ext w
  rcases w with ⟨a', s⟩ | b' <;> simp [pairQuot]

/-- The collapsed table of `padPoint x` on `A ⊕ B` is equal to `contract pairQuot x`. -/
theorem collapsed_padPoint {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (x : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ) :
    collapsed (padPoint x) = contract pairQuot x := by
  funext i j
  by_cases h : i = j
  · subst h
    simp [collapsed, contract]
  · simp only [collapsed, contract, h, ↓reduceIte]
    rcases i with a | b <;> rcases j with a' | b'
    · have hne1 : (Sum.inl (a, false) : (A × Bool) ⊕ B) ≠ Sum.inl (a, true) := by simp
      have hne2 : (Sum.inl (a', false) : (A × Bool) ⊕ B) ≠ Sum.inl (a', true) := by simp
      simp only [filter_pairQuot_inl, sum_pair hne1, sum_pair hne2, Fintype.sum_bool,
        padPoint_inl_inl]
      ring
    · have hne : (Sum.inl (a, false) : (A × Bool) ⊕ B) ≠ Sum.inl (a, true) := by simp
      simp only [filter_pairQuot_inl, filter_pairQuot_inr, sum_pair hne, sum_singleton,
        Fintype.sum_bool, padPoint_inl_inr]
      ring
    · have hne : (Sum.inl (a', false) : (A × Bool) ⊕ B) ≠ Sum.inl (a', true) := by simp
      simp only [filter_pairQuot_inl, filter_pairQuot_inr, sum_pair hne, sum_singleton,
        Fintype.sum_bool, padPoint_inr_inl]
      ring
    · have hbb' : b ≠ b' := fun he => h (congrArg Sum.inr he)
      simp only [filter_pairQuot_inr, sum_singleton, Fintype.sum_bool,
        padPoint_inr_inr_ne x hbb']
      ring

/-- Off-diagonal `A`-`A` entry of `collapsed (padPoint x)`. -/
theorem collapsed_padPoint_inl_inl {A B : Type} [DecidableEq A] [DecidableEq B]
    (x : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ)
    {a a' : A} (h : a ≠ a') :
    collapsed (padPoint x) (Sum.inl a) (Sum.inl a') =
      ∑ s : Bool, ∑ t : Bool, x (Sum.inl (a, s)) (Sum.inl (a', t)) := by
  have hij : (Sum.inl a : A ⊕ B) ≠ Sum.inl a' := fun he => h (Sum.inl.inj he)
  simp [collapsed, hij]

/-- Cross `A`-`B` entry of `collapsed (padPoint x)`. -/
theorem collapsed_padPoint_inl_inr {A B : Type} [DecidableEq A] [DecidableEq B]
    (x : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ)
    (a : A) (b : B) :
    collapsed (padPoint x) (Sum.inl a) (Sum.inr b) =
      ∑ s : Bool, x (Sum.inl (a, s)) (Sum.inr b) := by
  simp only [collapsed, reduceCtorEq, ↓reduceIte, Fintype.sum_bool, padPoint_inl_inr]
  ring

/-- Cross `B`-`A` entry of `collapsed (padPoint x)`. -/
theorem collapsed_padPoint_inr_inl {A B : Type} [DecidableEq A] [DecidableEq B]
    (x : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ)
    (b : B) (a : A) :
    collapsed (padPoint x) (Sum.inr b) (Sum.inl a) =
      ∑ t : Bool, x (Sum.inr b) (Sum.inl (a, t)) := by
  simp only [collapsed, reduceCtorEq, ↓reduceIte, Fintype.sum_bool, padPoint_inr_inl]
  ring

/-- Off-diagonal `B`-`B` entry of `collapsed (padPoint x)`. -/
theorem collapsed_padPoint_inr_inr {A B : Type} [DecidableEq A] [DecidableEq B]
    (x : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ)
    {b b' : B} (h : b ≠ b') :
    collapsed (padPoint x) (Sum.inr b) (Sum.inr b') = x (Sum.inr b) (Sum.inr b') := by
  have hij : (Sum.inr b : A ⊕ B) ≠ Sum.inr b' := fun he => h (Sum.inr.inj he)
  simp only [collapsed, hij, ↓reduceIte, Fintype.sum_bool, padPoint_inr_inr_ne x h]
  ring

/-- `meanDist (padCost c)` on two actual pairs in `A`. -/
theorem meanDist_padCost_inl_inl {A B : Type}
    (c : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ)
    (a a' : A) :
    meanDist (padCost c) (Sum.inl a) (Sum.inl a') =
      min ((c (Sum.inl (a, false)) (Sum.inl (a', false)) +
            c (Sum.inl (a, true)) (Sum.inl (a', true))) / 2)
        ((c (Sum.inl (a, false)) (Sum.inl (a', true)) +
          c (Sum.inl (a, true)) (Sum.inl (a', false))) / 2) :=
  rfl

/-- `meanDist (padCost c)` between an actual pair in `A` and a singleton in `B`. -/
theorem meanDist_padCost_inl_inr {A B : Type}
    (c : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ)
    (a : A) (b : B) :
    meanDist (padCost c) (Sum.inl a) (Sum.inr b) =
      (c (Sum.inl (a, false)) (Sum.inr b) + c (Sum.inl (a, true)) (Sum.inr b)) / 2 := by
  simp [meanDist, padCost, padProj]

/-- `meanDist (padCost c)` between a singleton in `B` and an actual pair in `A`. -/
theorem meanDist_padCost_inr_inl {A B : Type}
    (c : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ)
    (b : B) (a : A) :
    meanDist (padCost c) (Sum.inr b) (Sum.inl a) =
      (c (Sum.inr b) (Sum.inl (a, false)) + c (Sum.inr b) (Sum.inl (a, true))) / 2 := by
  simp [meanDist, padCost, padProj, add_comm]

/-- `meanDist (padCost c)` between two singletons in `B`. -/
theorem meanDist_padCost_inr_inr {A B : Type}
    (c : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ)
    (b b' : B) :
    meanDist (padCost c) (Sum.inr b) (Sum.inr b') = c (Sum.inr b) (Sum.inr b') := by
  simp only [meanDist, padCost, padProj, min_self]
  ring

/-- Each singleton pair in `B` has zero imbalance in `padPoint x`. -/
theorem imbalance_padPoint_inr {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (x : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ) (b : B) :
    imbalance (padPoint x) (Sum.inr b) = 0 := by
  unfold imbalance
  refine sum_eq_zero fun j hj => ?_
  have hne : j ≠ Sum.inr b := (mem_erase.mp hj).1
  have htwin : ∀ t : Bool, padPoint x (Sum.inr b, false) (j, t) =
      padPoint x (Sum.inr b, true) (j, t) :=
    fun t => padPoint_twin_eq x b false hne
  have hne' : (Sum.inr b : A ⊕ B) ≠ j := hne.symm
  simp only [collapsed, hne', ↓reduceIte, Fintype.sum_bool, htwin]
  rw [show padPoint x (Sum.inr b, true) (j, true) + padPoint x (Sum.inr b, true) (j, false) -
      (padPoint x (Sum.inr b, true) (j, true) + padPoint x (Sum.inr b, true) (j, false) +
        (padPoint x (Sum.inr b, true) (j, true) + padPoint x (Sum.inr b, true) (j, false))) / 2 =
      0 by ring, abs_zero]

/-- Formula for the imbalance of an actual pair `a : A` in `padPoint x`. -/
theorem imbalance_padPoint_inl {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (x : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ) (a : A) :
    imbalance (padPoint x) (Sum.inl a) =
      (∑ a' ∈ univ.erase a,
        |(∑ t : Bool, x (Sum.inl (a, false)) (Sum.inl (a', t))) -
          (∑ t : Bool, x (Sum.inl (a, true)) (Sum.inl (a', t)))| / 2) +
      ∑ b : B,
        |x (Sum.inl (a, false)) (Sum.inr b) - x (Sum.inl (a, true)) (Sum.inr b)| / 2 := by
  unfold imbalance
  let f : A ⊕ B → ℝ := fun j =>
    |(∑ t : Bool, padPoint x (Sum.inl a, false) (j, t)) -
      collapsed (padPoint x) (Sum.inl a) j / 2|
  change ∑ j ∈ univ.erase (Sum.inl a), f j = _
  have hfull : ∑ j ∈ univ.erase (Sum.inl a), f j =
      (∑ j : A ⊕ B, f j) - f (Sum.inl a) := by
    rw [← add_sum_erase univ f (mem_univ (Sum.inl a))]
    ring
  rw [hfull, Fintype.sum_sum_type]
  have hA : (∑ a' : A, f (Sum.inl a')) - f (Sum.inl a) =
      ∑ a' ∈ univ.erase a, f (Sum.inl a') := by
    rw [← add_sum_erase univ (fun a' => f (Sum.inl a')) (mem_univ a)]
    ring
  rw [add_sub_right_comm, hA]
  congr 1
  · refine sum_congr rfl fun a' ha' => ?_
    have haa' : a ≠ a' := (mem_erase.mp ha').1.symm
    dsimp only [f]
    rw [collapsed_padPoint_inl_inl x haa']
    have hdiff :
        (∑ t : Bool, padPoint x (Sum.inl a, false) (Sum.inl a', t)) -
          (∑ s : Bool, ∑ t : Bool, x (Sum.inl (a, s)) (Sum.inl (a', t))) / 2 =
        ((∑ t : Bool, x (Sum.inl (a, false)) (Sum.inl (a', t))) -
          (∑ t : Bool, x (Sum.inl (a, true)) (Sum.inl (a', t)))) / 2 := by
      simp only [Fintype.sum_bool, padPoint_inl_inl]
      ring
    rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  · refine sum_congr rfl fun b _ => ?_
    dsimp only [f]
    rw [collapsed_padPoint_inl_inr]
    have hdiff :
        (∑ t : Bool, padPoint x (Sum.inl a, false) (Sum.inr b, t)) -
          (∑ s : Bool, x (Sum.inl (a, s)) (Sum.inr b)) / 2 =
        (x (Sum.inl (a, false)) (Sum.inr b) - x (Sum.inl (a, true)) (Sum.inr b)) / 2 := by
      simp only [Fintype.sum_bool, padPoint_inl_inr]
      ring
    rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- In the pair-contraction credit sum, all singleton `B` terms are zero. -/
theorem creditSum_padPoint {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    {c x : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ}
    (hzero : ∀ u, c u u = 0) :
    (∑ i : A ⊕ B,
      (4 * padPoint x (i, false) (i, true) - 3 - 4 * imbalance (padPoint x) i) *
        padCost c (i, false) (i, true)) =
    ∑ a : A,
      (4 * x (Sum.inl (a, false)) (Sum.inl (a, true)) - 3 -
        4 * imbalance (padPoint x) (Sum.inl a)) *
        c (Sum.inl (a, false)) (Sum.inl (a, true)) := by
  rw [Fintype.sum_sum_type]
  have hB :
      (∑ b : B,
        (4 * padPoint x (Sum.inr b, false) (Sum.inr b, true) - 3 -
          4 * imbalance (padPoint x) (Sum.inr b)) *
          padCost c (Sum.inr b, false) (Sum.inr b, true)) = 0 := by
    refine sum_eq_zero fun b _ => ?_
    rw [padCost_rung_inr hzero b, mul_zero]
  rw [hB, add_zero]
  rfl

/-- When `B` is nonempty, the minimum rung cost of `padCost c` is `0`. -/
theorem inf_rung_padCost_eq_zero {A B : Type} [Fintype A] [Fintype B] [Nonempty B]
    {c : ((A × Bool) ⊕ B) → ((A × Bool) ⊕ B) → ℝ}
    (hcsym : ∀ u v, c u v = c v u)
    (hzero : ∀ u, c u u = 0)
    (hctri : ∀ u v w, c u w ≤ c u v + c v w) :
    (univ.inf' univ_nonempty fun i : A ⊕ B => padCost c (i, false) (i, true)) = 0 := by
  obtain ⟨b⟩ := ‹Nonempty B›
  apply le_antisymm
  · calc
      (univ.inf' univ_nonempty fun i : A ⊕ B => padCost c (i, false) (i, true))
          ≤ padCost c (Sum.inr b, false) (Sum.inr b, true) :=
        Finset.inf'_le (fun i : A ⊕ B => padCost c (i, false) (i, true)) (mem_univ (Sum.inr b))
      _ = 0 := padCost_rung_inr hzero b
  · refine Finset.le_inf' univ_nonempty _ fun i _ => ?_
    have htri := padCost_triangle hctri (i, false) (i, true) (i, false)
    have hsym := padCost_symm hcsym (i, true) (i, false)
    have hdiag := padCost_diag hzero (i, false)
    linarith

end PairMeanAPI

#print axioms padProj_padLift
#print axioms padProj_surjective
#print axioms pairQuot_padProj
#print axioms padCost_symm
#print axioms padCost_diag
#print axioms padCost_triangle
#print axioms padPoint_symm
#print axioms padPoint_diag
#print axioms padPoint_nonneg
#print axioms padPoint_row_sum
#print axioms padPoint_degree
#print axioms contract_padProj_padPoint
#print axioms cutWeight_padPoint_pullback
#print axioms objective_padCost_padPoint
#print axioms cutWeight_padPoint_ge_two_of_split
#print axioms padPoint_subtourFeasible
#print axioms collapsed_padPoint
#print axioms imbalance_padPoint_inr
#print axioms imbalance_padPoint_inl
#print axioms creditSum_padPoint
#print axioms inf_rung_padCost_eq_zero

end PairMeanCost
