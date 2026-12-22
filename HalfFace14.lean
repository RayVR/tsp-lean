import CycleMidpoint.Progress
import EndCycle
import FactorOptimum
import FixedLift.Pull
import FourInterpolate
import TourSymmetry

/-!
# A metric with optimal points on all grids of denominator two or more

The cycle has 14 edges. Its two alternating classes give two obstructions to integrality.
The optimal face has a unique half-integral point. It is the midpoint of two points with thirds.
-/

namespace HalfFace14

open Finset FractionalCuts PairMeanCost TightChain
open scoped BigOperators

abbrev City := Fin 14

inductive Level
  | minus
  | middle
  | plus
  deriving DecidableEq

def next : City → City := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 0]

def mate : City → City := ![4, 10, 12, 8, 0, 11, 9, 13, 3, 6, 1, 5, 2, 7]

def cycleWeight : Level → City → ℕ
  | .middle, _ => 3
  | .plus, i => if i.val % 2 = 0 then 4 else 2
  | .minus, i => if i.val % 2 = 0 then 2 else 4

def weight (q : Level) (i j : City) : ℕ :=
  if j = mate i then 6
  else if j = next i then cycleWeight q i
  else if i = next j then cycleWeight q j
  else 0

noncomputable def point (q : Level) (i j : City) : ℝ := weight q i j / 6

def natCut (q : Level) (U : Finset City) : ℕ :=
  ∑ i ∈ U, ∑ j ∈ Uᶜ, weight q i j

def evenCut : Finset City := {0, 13, 7, 8, 3, 4}

def oddCut : Finset City := {0, 1, 10, 11, 5, 4}

/-- The matching and one class of alternating edges give two cycles. -/
private def step : Bool → City → City
  | true => ![1,10,3,8,0,4,7,13,9,6,11,5,2,12]
  | false => ![13,2,12,4,0,6,9,8,3,10,1,5,11,7]

private def side (b : Bool) := if b then oddCut else evenCut

private def exits (b : Bool) (U : Finset City) : ℕ :=
  ∑ i ∈ U, ∑ j ∈ Uᶜ, if step b i = j then 1 else 0

private theorem closed_side (b : Bool) (U : Finset City)
    (hne : U.Nonempty) (hp : U ≠ univ) (h : exits b U = 0) :
    U = side b ∨ U = (side b)ᶜ := by
  have hs (i : City) (hi : i ∈ U) : step b i ∈ U := by
    by_contra ho
    obtain he := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h i hi
    have hb := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp he
      (step b i) (mem_compl.mpr ho)
    simp at hb
  have reach : ∀ t : Bool, ∀ i j : City, (i ∈ side t ↔ j ∈ side t) →
      ∃ k : Fin 8, (step t)^[k.val] i = j := by decide +kernel
  have same {i j : City} (hi : i ∈ U) (hij : i ∈ side b ↔ j ∈ side b) : j ∈ U := by
    obtain ⟨k,hk⟩ := reach b i j hij
    subst j
    exact Set.MapsTo.iterate (s := (U : Set City)) (f := step b)
      (fun {u} => hs u) k.val hi
  obtain ⟨i,hi⟩ := hne
  obtain ⟨j,hj⟩ := (compl_ne_univ_iff_nonempty Uᶜ).mp (by simpa using hp)
  have hij : ¬(i ∈ side b ↔ j ∈ side b) := fun h => mem_compl.mp hj (same hi h)
  by_cases hx : i ∈ side b
  · left
    ext k
    have hj' : j ∉ side b := fun h => hij (iff_of_true hx h)
    refine ⟨?_, fun hk => same hi (iff_of_true hx hk)⟩
    intro hk
    by_contra hn
    exact mem_compl.mp hj (same hk (iff_of_false hn hj'))
  · right
    ext k
    rw [mem_compl]
    exact ⟨fun hk h => mem_compl.mp hj (same hk (by tauto)), fun hk => same hi (by tauto)⟩

private theorem endpoint_cuts (q : Level) (hq : q = .minus ∨ q = .plus)
    (U : Finset City) (hne : U.Nonempty) (hp : U ≠ univ) : 12 ≤ natCut q U := by
  by_contra hc
  have special (b : Bool) : 12 ≤ natCut q (side b) ∧ 12 ≤ natCut q (side b)ᶜ := by
    rcases hq with rfl | rfl <;> cases b <;> decide +kernel
  have h₁ (b) : 0 < exits b U := by
    by_contra! h
    rcases closed_side b U hne hp (Nat.eq_zero_of_le_zero h) with rfl | rfl
    · exact hc (special b).1
    · exact hc (special b).2
  have h₂ (b) : 0 < exits b Uᶜ := by
    by_contra! h
    have hp' : Uᶜ ≠ univ := (compl_ne_univ_iff_nonempty U).mpr hne
    rcases closed_side b Uᶜ ((compl_ne_univ_iff_nonempty Uᶜ).mp (by simpa using hp))
      hp' (Nat.eq_zero_of_le_zero h) with he | he
    · rw [← compl_compl U,he] at hc
      exact hc (special b).2
    · rw [← compl_compl U,he,compl_compl] at hc
      exact hc (special b).1
  let t := decide (q = .plus)
  have hval : natCut q U = 4 * (exits t U + exits t Uᶜ) +
      2 * (exits (!t) U + exits (!t) Uᶜ) := by
    have hrev (b) : exits b Uᶜ =
        ∑ i ∈ U, ∑ j ∈ Uᶜ, if step b j = i then 1 else 0 := by
      rw [exits, compl_compl, sum_comm]
    rw [hrev,hrev]
    unfold natCut exits
    simp only [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    clear hi hj
    dsimp [t]
    revert i j
    rcases hq with rfl | rfl <;> decide +kernel
  have := h₁ t
  have := h₁ (!t)
  have := h₂ t
  have := h₂ (!t)
  omega

private theorem cutWeight_point (q : Level) (U : Finset City) :
    cutWeight (point q) U = natCut q U / 6 := by
  unfold cutWeight crossWeight point natCut
  push_cast
  simp only [div_eq_mul_inv]
  simp_rw [sum_mul]

private theorem endpoint_feasible (q : Level) (hq : q = .minus ∨ q = .plus) :
    SubtourFeasible (point q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    have hw : weight q i j = weight q j i := by
      revert i j
      rcases hq with rfl | rfl <;> decide
    simp [point, hw]
  · intro i
    simp [point]
    revert i
    rcases hq with rfl | rfl <;> decide
  · intro i j
    exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
  · intro i
    unfold degree
    rw [cutWeight_point]
    have hrow : ∑ j, weight q i j = 12 := by
      revert i
      rcases hq with rfl | rfl <;> decide
    have hdiag : weight q i i = 0 := by
      revert i
      rcases hq with rfl | rfl <;> decide
    simp only [natCut, sum_singleton, mem_compl, mem_singleton, not_false_eq_true,
      sum_ite_irrel]
    have hc : ({i} : Finset City)ᶜ = univ.erase i := by ext; simp
    rw [hc]
    have : ∑ j ∈ univ.erase i, weight q i j = 12 := by
      have he := sum_erase_add (s := univ) (f := fun j => weight q i j) (mem_univ i)
      simpa [hdiag] using he.trans hrow
    norm_num [this]
  · intro U hne hproper
    rw [cutWeight_point]
    have h := endpoint_cuts q hq U hne hproper
    have hr : (12 : ℝ) ≤ natCut q U := by exact_mod_cast h
    linarith

theorem minus_feasible : SubtourFeasible (point .minus) :=
  endpoint_feasible .minus (.inl rfl)

theorem plus_feasible : SubtourFeasible (point .plus) :=
  endpoint_feasible .plus (.inr rfl)

private theorem point_average (i j : City) :
    point .minus i j + point .plus i j = 2 * point .middle i j := by
  unfold point
  have h : weight .minus i j + weight .plus i j = 2 * weight .middle i j := by
    revert i j
    decide
  have hr : (weight .minus i j : ℝ) + weight .plus i j =
      2 * weight .middle i j := by exact_mod_cast h
  linarith

theorem middle_feasible : SubtourFeasible (point .middle) := by
  have h := subtourFeasible_convex minus_feasible plus_feasible
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  convert h using 1
  funext i j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [point_average i j]

private theorem middle_weight_cases (i j : City) :
    weight .middle i j = 0 ∨ weight .middle i j = 3 ∨ weight .middle i j = 6 := by
  revert i j
  decide +kernel

theorem middle_half : CycleMidpoint.Half (point .middle) := by
  intro i j
  rcases middle_weight_cases i j with h | h | h
  · exact .inl (by simp [point, h])
  · exact .inr (.inl (by norm_num [point, h]))
  · exact .inr (.inr (by norm_num [point, h]))

theorem middle_not_extreme :
    point .middle ∉ Set.extremePoints ℝ {y : City → City → ℝ | SubtourFeasible y} := by
  intro h
  have hsegment : point .middle ∈ openSegment ℝ (point .minus) (point .plus) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext i j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [point_average i j]
  have heq := (h.2 minus_feasible plus_feasible hsegment).1
  have he := congrFun (congrFun heq 0) 1
  simp [point, weight, next, mate, cycleWeight] at he
  norm_num at he

def edge (y : City → City → ℝ) (i : City) : ℝ := y i (next i)

def activeCut (U : Finset City) : Finset (City × City) :=
  (U ×ˢ Uᶜ).filter fun e => weight .middle e.1 e.2 ≠ 0

private theorem active_even : activeCut evenCut =
    {(0, 1), (3, 2), (4, 5), (7, 6), (8, 9), (13, 12)} := by
  decide

private theorem active_odd : activeCut oddCut =
    {(1, 2), (4, 3), (5, 6), (10, 9), (11, 12), (0, 13)} := by
  decide

private theorem support (i : City) :
    univ.filter (fun j => weight .middle (next i) j ≠ 0) =
      {i, next (next i), mate (next i)} := by
  fin_cases i <;> decide

private theorem half_edge {i j : City} (h : weight .middle i j = 3) :
    ∃ k : City, (i = k ∧ j = next k) ∨ (j = k ∧ i = next k) := by
  revert i j
  decide

def faceCostN (i j : City) : ℕ :=
  if i = j then 0
  else if weight .middle i j = 6 then 1
  else if weight .middle i j = 3 then 2
  else 3

def faceCost (i j : City) : ℝ := faceCostN i j

theorem faceCost_zero (i : City) : faceCost i i = 0 := by simp [faceCost, faceCostN]

theorem faceCost_pos {i j : City} (h : i ≠ j) : 0 < faceCost i j := by
  unfold faceCost faceCostN
  simp only [h, ↓reduceIte, Nat.cast_pos]
  split <;> norm_num
  split <;> norm_num

theorem faceCost_symm (i j : City) : faceCost i j = faceCost j i := by
  have h : faceCostN i j = faceCostN j i := by
    revert i j
    decide +kernel
  simpa [faceCost] using congrArg (fun n : ℕ => (n : ℝ)) h

theorem faceCost_triangle (i j k : City) : faceCost i k ≤ faceCost i j + faceCost j k := by
  have h : faceCostN i k ≤ faceCostN i j + faceCostN j k := by
    revert i j k
    decide +kernel
  change (faceCostN i k : ℝ) ≤ faceCostN i j + faceCostN j k
  exact_mod_cast h

/-- The excess above 21 comes from chord deficits and weight on pairs off the support. -/
private def excess (y : City → City → ℝ) (i j : City) : ℝ :=
  if j = mate i then 1 - y i j
  else if weight .middle i j = 0 then y i j
  else 0

private theorem excess_nonneg {y : City → City → ℝ} (hy : SubtourFeasible y)
    (i j : City) : 0 ≤ excess y i j := by
  unfold excess
  split
  · subst j
    exact sub_nonneg.mpr (HalfCuts.subtour_edge_le_one (by norm_num) hy
      (show i ≠ mate i by revert i; decide))
  · split
    · exact hy.nonneg _ _
    · exact le_rfl

private theorem faceCost_objective {y : City → City → ℝ} (hy : SubtourFeasible y) :
    objective faceCost y = 21 + (∑ i, ∑ j, excess y i j) / 2 := by
  have hentry (i j : City) : faceCost i j * y i j =
      2 * y i j - (if j = mate i then 1 else 0) + excess y i j := by
    by_cases h : i = j
    · subst j
      have hne : i ≠ mate i := by revert i; decide
      simp [hy.diag_zero, excess, hne]
    by_cases he : j = mate i
    · subst j
      have hm : weight .middle i (mate i) = 6 := by revert i; decide
      norm_num [faceCost, faceCostN, h, excess, hm]
      ring
    have hne : weight .middle i j ≠ 6 := by
      intro hw
      exact he ((show ∀ a b, weight .middle a b = 6 → b = mate a by decide) i j hw)
    rcases middle_weight_cases i j with h' | h' | h'
    · norm_num [faceCost, faceCostN, h, excess, he, h']
      ring
    · norm_num [faceCost, faceCostN, h, excess, he, h']
    · contradiction
  unfold objective
  simp_rw [hentry, sum_add_distrib, sum_sub_distrib, ← mul_sum, hy.row_sum]
  norm_num
  ring

private theorem point_cost (q : Level) (h : SubtourFeasible (point q)) :
    objective faceCost (point q) = 21 := by
  have hzero (i j : City) : excess (point q) i j = 0 := by
    unfold excess point
    split
    · subst j
      norm_num [weight]
    · split
      · rename_i _ hj
        have : weight q i j = 0 :=
          (show ∀ a b, weight .middle a b = 0 → weight q a b = 0 by cases q <;> decide) i j hj
        simp [this]
      · rfl
  simp [faceCost_objective h, hzero]

theorem middle_cost : objective faceCost (point .middle) = 21 :=
  point_cost _ middle_feasible

theorem middle_optimum : IsLPOptimum faceCost (point .middle) := by
  refine ⟨middle_feasible, fun y hy ↦ ?_⟩
  rw [middle_cost, faceCost_objective hy]
  exact le_add_of_nonneg_right (div_nonneg
    (sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ excess_nonneg hy i j) (by norm_num))

private theorem fixed_entries {y : City → City → ℝ} (hy : IsLPOptimum faceCost y) :
    (∀ i j, weight .middle i j = 0 → y i j = 0) ∧ (∀ i, y i (mate i) = 1) := by
  have hv := hy.2 (point .middle) middle_feasible
  rw [middle_cost, faceCost_objective hy.1] at hv
  have hz : ∑ i, ∑ j, excess y i j = 0 :=
    le_antisymm (by linarith) (sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ excess_nonneg hy.1 i j)
  have h (i j : City) : excess y i j = 0 := by
    have hi := (sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ sum_nonneg fun j _ ↦ excess_nonneg hy.1 i j)).mp hz i (mem_univ _)
    exact (sum_eq_zero_iff_of_nonneg (fun j _ ↦ excess_nonneg hy.1 i j)).mp hi j (mem_univ _)
  constructor
  · intro i j hw
    have hne : j ≠ mate i := by
      rintro rfl
      simp [weight] at hw
    simpa [excess, hw, hne] using h i j
  · intro i
    exact (sub_eq_zero.mp (by simpa [excess] using h i (mate i))).symm

private theorem cycle_values {y : City → City → ℝ} (ho : IsLPOptimum faceCost y) :
    (∀ i, edge y i = if i.val % 2 = 0 then edge y 0 else 1 - edge y 0) ∧
      1 / 3 ≤ edge y 0 ∧ edge y 0 ≤ 2 / 3 := by
  obtain ⟨hzero', hone⟩ := fixed_entries ho
  have hy := ho.1
  have hrow (i : City) :
      ∑ j ∈ univ.filter (fun j => weight .middle i j ≠ 0), y i j = 2 := by
    calc
      ∑ j ∈ univ.filter (fun j => weight .middle i j ≠ 0), y i j = ∑ j, y i j := by
        apply sum_subset (filter_subset _ _)
        intro j _ hj
        apply hzero' i j
        by_contra hn
        exact hj (mem_filter.mpr ⟨mem_univ j, hn⟩)
      _ = 2 := hy.row_sum i
  have hpair (i : City) : edge y i + edge y (next i) = 1 := by
    have h := hrow (next i)
    have hs := hy.symm (next i) i
    have hm := hone (next i)
    have hsep : i ≠ next (next i) ∧ i ≠ mate (next i) ∧
        next (next i) ≠ mate (next i) := by clear h hs hm; revert i; decide
    rw [support i] at h
    simp [hsep.1, hsep.2.1, hsep.2.2, hm, hs] at h
    unfold edge
    linarith
  have htwo (i : City) : edge y (next (next i)) = edge y i := by
    linarith [hpair i, hpair (next i)]
  have hcut (U : Finset City) :
      cutWeight y U = ∑ e ∈ activeCut U, y e.1 e.2 := by
    unfold cutWeight crossWeight
    rw [← sum_product U Uᶜ (fun e => y e.1 e.2)]
    unfold activeCut
    symm
    apply sum_subset (filter_subset _ _)
    intro e he hnot
    by_cases hz : weight .middle e.1 e.2 = 0
    · exact hzero' _ _ hz
    · exact False.elim (hnot (mem_filter.mpr ⟨he, hz⟩))
  have halt (i : City) : edge y i = if i.val % 2 = 0 then edge y 0 else 1 - edge y 0 := by
    let start : City := if i.val % 2 = 0 then 0 else 1
    let step2 : City → City := fun u ↦ next (next u)
    obtain ⟨k,hk⟩ : ∃ k : Fin 7, step2^[k.val] start = i := by
      unfold step2 start
      revert i
      decide +kernel
    have same (m : ℕ) : edge y (step2^[m] start) = edge y start := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact (htwo _).trans ih
    have h := same k.val
    rw [hk] at h
    refine h.trans ?_
    unfold start
    split
    · rfl
    · have hp : edge y 0 + edge y 1 = 1 := hpair 0
      linarith
  refine ⟨halt, ?_, ?_⟩
  · have hc := hy.subtour evenCut (by decide) (by decide)
    rw [hcut, active_even] at hc
    simp at hc
    rw [hy.symm 3 2, hy.symm 7 6, hy.symm 13 12] at hc
    change 2 ≤ edge y 0 + (edge y 2 + (edge y 4 + (edge y 6 + (edge y 8 + edge y 12)))) at hc
    simp (config := { decide := true }) [halt 2, halt 4, halt 6, halt 8, halt 12] at hc
    linarith
  · have hc := hy.subtour oddCut (by decide) (by decide)
    rw [hcut, active_odd] at hc
    simp at hc
    rw [hy.symm 4 3, hy.symm 10 9, hy.symm 0 13] at hc
    change 2 ≤ edge y 1 + (edge y 3 + (edge y 5 + (edge y 9 + (edge y 11 + edge y 13)))) at hc
    simp (config := { decide := true }) [halt 1, halt 3, halt 5, halt 9, halt 11, halt 13] at hc
    linarith

/-- One edge value determines the full optimum. -/
private theorem eq_of_edge {x y : City → City → ℝ} (hx : IsLPOptimum faceCost x)
    (hy : IsLPOptimum faceCost y) (h : edge x 0 = edge y 0) : x = y := by
  have he (i : City) : edge x i = edge y i := by
    exact ((cycle_values hx).1 i).trans (by rw [h]; exact ((cycle_values hy).1 i).symm)
  funext i j
  rcases middle_weight_cases i j with h0 | h3 | h6
  · rw [(fixed_entries hx).1 i j h0, (fixed_entries hy).1 i j h0]
  · obtain ⟨l,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := half_edge h3
    · exact he _
    · rw [hx.1.symm, hy.1.symm]
      exact he _
  · have hm : j = mate i :=
      (show ∀ a b, weight .middle a b = 6 → b = mate a by decide) i j h6
    rw [hm, (fixed_entries hx).2, (fixed_entries hy).2]

/-- The optimal face is a segment with end values one third and two thirds. -/
theorem optimal_value_iff (a : ℝ) :
    (∃! y, IsLPOptimum faceCost y ∧ edge y 0 = a) ↔ 1 / 3 ≤ a ∧ a ≤ 2 / 3 := by
  constructor
  · rintro ⟨y, ⟨ho, rfl⟩, _⟩
    exact (cycle_values ho).2
  rintro ⟨h₁,h₂⟩
  let t := 3 * a - 1
  let y := affinePoint (point .minus) (point .plus) t
  have hf : SubtourFeasible y :=
    subtourFeasible_convex minus_feasible plus_feasible
      (a := 1 - t) (b := t) (by dsimp [t]; linarith) (by dsimp [t]; linarith) (by ring)
  have hy : IsLPOptimum faceCost y := by
    refine ⟨hf, fun z hz ↦ le_trans (le_of_eq ?_) (middle_optimum.2 z hz)⟩
    rw [middle_cost]
    unfold y
    rw [objective_affinePoint, point_cost .minus minus_feasible, point_cost .plus plus_feasible]
    ring
  have hv : edge y 0 = a := by
    have hne : (1 : City) ≠ 4 := by decide
    norm_num [hne, edge, y, affinePoint, point, weight, mate, next, cycleWeight, t]
    ring
  exact ⟨y, ⟨hy, hv⟩, fun _ hz ↦ eq_of_edge hz.1 hy (hz.2.trans hv.symm)⟩

theorem half_optimum_eq_middle {y : City → City → ℝ}
    (hy : IsLPOptimum faceCost y) (hh : CycleMidpoint.Half y) :
    y = point .middle := by
  apply eq_of_edge hy middle_optimum
  have h := (cycle_values hy).2
  have hc : edge (point .middle) 0 = 1 / 2 := by
    have hne : (1 : City) ≠ 4 := by decide
    norm_num [hne, edge, point, weight, mate, next, cycleWeight]
  rw [hc]
  rcases hh 0 (next 0) with h' | h' | h'
  · change edge y 0 = 0 at h'
    linarith
  · exact h'
  · change edge y 0 = 1 at h'
    linarith

def halfExtreme : Set (City → City → ℝ) :=
  {y | y ∈ Set.extremePoints ℝ {z | SubtourFeasible z} ∧ CycleMidpoint.Half y}

theorem no_half_optimal_extreme {y : City → City → ℝ}
    (hy : IsLPOptimum faceCost y) (hh : CycleMidpoint.Half y) :
    y ∉ Set.extremePoints ℝ {z | SubtourFeasible z} := by
  intro hextreme
  rw [half_optimum_eq_middle hy hh] at hextreme
  exact middle_not_extreme hextreme

theorem middle_not_half_extreme_hull :
    point .middle ∉ convexHull ℝ halfExtreme := by
  intro hc
  obtain ⟨y,hy,hle⟩ := minimum_of_mixture hc faceCost
  exact no_half_optimal_extreme ⟨hy.1.1, fun z hz ↦ hle.trans (middle_optimum.2 z hz)⟩ hy.2 hy.1

/-- The integers between k / 3 and 2k / 3 index the optimal points on the k-grid. -/
theorem grid_value_iff (k m : ℕ) (hk : 0 < k) :
    (∃! y, IsLPOptimum faceCost y ∧ NatScaled k y ∧ k * edge y 0 = (m : ℝ)) ↔
      k ≤ 3 * m ∧ 3 * m ≤ 2 * k := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hbounds : (1 / 3 ≤ (m : ℝ) / k ∧ (m : ℝ) / k ≤ 2 / 3) ↔
      k ≤ 3 * m ∧ 3 * m ≤ 2 * k := by
    rw [le_div_iff₀ hk', div_le_iff₀ hk']
    have : (1 / 3 * k ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 / 3 * k) ↔
        (k : ℝ) ≤ 3 * m ∧ 3 * (m : ℝ) ≤ 2 * k := by
      constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
    rw [this]
    norm_cast
  rw [← hbounds, ← optimal_value_iff]
  have he (y : City → City → ℝ) : edge y 0 = (m : ℝ) / k ↔ k * edge y 0 = (m : ℝ) := by
    rw [eq_div_iff hk'.ne', mul_comm]
  constructor
  · rintro ⟨y,⟨hy,_,hv⟩,_⟩
    exact ⟨y,⟨hy,(he y).mpr hv⟩, fun _ hz ↦ eq_of_edge hz.1 hy
      (hz.2.trans ((he y).mpr hv).symm)⟩
  rintro ⟨y,⟨hy,hv⟩,hu⟩
  refine ⟨y, ⟨hy, ?_, (he y).mp hv⟩, fun z hz ↦ hu z ⟨hz.1,(he z).mpr hz.2.2⟩⟩
  have hm := (hbounds.mp (by rw [← hv]; exact (cycle_values hy).2)).2
  have hed (i : City) : ∃ n : ℕ, (k : ℝ) * edge y i = n := by
    rw [(cycle_values hy).1 i]
    split
    · exact ⟨m, (he y).mp hv⟩
    · refine ⟨k - m, ?_⟩
      rw [Nat.cast_sub (by omega : m ≤ k), mul_sub, mul_one, (he y).mp hv]
  intro i j
  rcases middle_weight_cases i j with h0 | h3 | h6
  · exact ⟨0, by simp [(fixed_entries hy).1 i j h0]⟩
  · obtain ⟨l,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := half_edge h3
    · exact hed _
    · rw [hy.1.symm]
      exact hed _
  · have hm : j = mate i :=
      (show ∀ a b, weight .middle a b = 6 → b = mate a by decide) i j h6
    exact ⟨k, by rw [hm, (fixed_entries hy).2, mul_one]⟩

theorem grid_optimum_iff (k : ℕ) (hk : 0 < k) :
    (∃ y, IsLPOptimum faceCost y ∧ NatScaled k y) ↔ 2 ≤ k := by
  constructor
  · rintro ⟨y,hy,hg⟩
    obtain ⟨m,hm⟩ := hg 0 (next 0)
    have h := (grid_value_iff k m hk).mp
      ⟨y, ⟨hy,hg,hm⟩, fun z hz ↦ eq_of_edge hz.1 hy
        (mul_left_cancel₀ (by positivity : (k : ℝ) ≠ 0) (hz.2.2.trans hm.symm))⟩
    omega
  · intro h
    obtain ⟨y,⟨hy,hg,_⟩,_⟩ := (grid_value_iff k (k / 2) hk).mpr (by omega)
    exact ⟨y,hy,hg⟩

/-- The same classification holds on all finite sets of copies of the cities. -/
theorem grid_optimum_copies_iff {U : Type} [Fintype U] [DecidableEq U] (π : U → City)
    (hπ : Function.Surjective π) (k : ℕ) (hk : 0 < k) :
    (∃ y, IsLPOptimum (fun u v ↦ faceCost (π u) (π v)) y ∧ NatScaled k y) ↔ 2 ≤ k := by
  have hn : 3 ≤ Fintype.card City := by norm_num
  rw [← grid_optimum_iff k hk]
  constructor
  · rintro ⟨z,hz,hg⟩
    obtain ⟨y,hy,hyg,hle⟩ := exists_fixed_contracted_of_surjective hk hπ hz.1 hg
    obtain ⟨a,ha,hag⟩ := (grid_optimum_iff 2 (by decide)).mpr le_rfl
    obtain ⟨t,ht,_,heq⟩ := exists_fixed_denominator_pullback hn π hπ ha.1 (by decide) hag
    have h := (hle faceCost faceCost_symm faceCost_zero faceCost_triangle).trans
      ((hz.2 t ht).trans (heq faceCost faceCost_zero).le)
    exact ⟨y,⟨hy,fun _ hw ↦ h.trans (ha.2 _ hw)⟩,hyg⟩
  · rintro ⟨y,hy,hg⟩
    obtain ⟨t,ht,htg,heq⟩ := exists_fixed_denominator_pullback hn π hπ hy.1 hk hg
    exact ⟨t, lp_optimum_of_surjective_lift hπ faceCost_symm faceCost_zero faceCost_triangle
      hy ht (heq faceCost faceCost_zero), htg⟩

open TSPRealTours

/-- The integral tour minimum exceeds the common minimum on all finer grids by one. -/
theorem tour_minimum :
    IsLeast {p : ℝ | ∃ r l, IsTour r l ∧ pathCost faceCost r l r = p} 22 := by
  constructor
  · refine ⟨0,[13,7,6,5,11,12,2,1,10,9,8,3,4],?_,?_⟩
    · unfold IsTour
      decide +kernel
    · simp only [pathCost, faceCost, ← Nat.cast_add]
      norm_cast
  rintro _ ⟨r,l,ht,rfl⟩
  obtain ⟨y,hy,ho⟩ := TourHull.mem_of_tour (by decide) ht
  obtain ⟨n,hn⟩ := HalfCuts.pathCost_natCast faceCostN r l r
  change pathCost faceCost r l r = n at hn
  have he := (ho faceCost faceCost_symm).trans hn
  have hlt : 21 < (n : ℝ) := by
    by_contra! h
    have hopt : IsLPOptimum faceCost y := by
      refine ⟨hy.1, fun z hz ↦ ?_⟩
      rw [he]
      exact h.trans (middle_cost ▸ middle_optimum.2 z hz)
    have hscaled : NatScaled 1 y := by
      intro i j
      rcases hy.2.1 i j with h0|h1
      · exact ⟨0, by simp [h0]⟩
      · exact ⟨1, by simp [h1]⟩
    exact (by decide : ¬2 ≤ 1) ((grid_optimum_iff 1 (by decide)).mp ⟨y,hopt,hscaled⟩)
  have hnat : 21 < n := by exact_mod_cast hlt
  rw [hn]
  exact_mod_cast (show 22 ≤ n by omega)

#print axioms tour_minimum
#print axioms optimal_value_iff
#print axioms middle_not_half_extreme_hull
#print axioms grid_value_iff
#print axioms grid_optimum_copies_iff

end HalfFace14
