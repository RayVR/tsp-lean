import SpareCover
import GraphRepresentation
import TourHull

/-!
# Two tours from a six-regular point

A symmetric point with row sum two and multiples of one third gives a six-regular multigraph.
Assume that each cut has at least four edges.
A set of at most three vertices must meet both shores of each four-edge cut.
This multigraph gives two tours with a total cost of three times the objective or less.
-/

namespace RailBridge.Uniform
open Finset TSPRealTours

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U : Finset V}

open FractionalCuts

variable {x y : V → V → ℝ}

omit [DecidableEq V] [DecidableEq E] in
private lemma evenState_of_deg_six
    (h6 : ∀ q : V → ℕ, (∑ e, (q (g e).1 + q (g e).2)) = 6 * ∑ v, q v) :
    EvenState g univ := by
  intro f
  have hcast := congrArg (Nat.cast : ℕ → ZMod 2) (h6 fun v => (f v).val)
  push_cast at hcast
  simp only [ZMod.natCast_zmod_val] at hcast
  rw [hcast]
  have hsix : (6 : ZMod 2) = 0 := rfl
  rw [hsix, zero_mul]

omit [Fintype V] [DecidableEq E] in
private lemma card_border_eq_boundary (U : Finset V) :
    (border g U).card = boundary g (fun i => decide (i ∈ U)) := by
  rw [border, boundary, card_filter]
  apply sum_congr rfl
  intro e _
  unfold jump
  by_cases h1 : (g e).1 ∈ U <;> by_cases h2 : (g e).2 ∈ U <;> simp [h1, h2]

/-- Give two tours with a total cost of three times the objective or less. -/
theorem six_regular_pair [Nontrivial V] (r : V)
    (hs : ∀ i j, y i j = y j i) (hz : ∀ i, y i i = 0)
    (hr : ∀ i, ∑ j, y i j = 2)
    (hscale : ∀ i j, ∃ m : ℕ, 3 * y i j = (m : ℝ))
    (h4 : ∀ U : Finset V, U.Nonempty → U ≠ univ → 4 ≤ 3 * cutWeight y U)
    (T : Finset V) (ht : T.card ≤ 3)
    (hit : ∀ U : Finset V, 3 * cutWeight y U = 4 → ∃ v ∈ U, v ∈ T) :
    ∃ L : Bool → List V, (∀ i, IsTour r (L i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j k, c i k ≤ c i j + c j k) →
        (∑ i, pathCost c r (L i) r) ≤ 3 * objective c y := by
  obtain ⟨E, hE, g, _, hdeg, hy⟩ := regular_representation hs hz hr 6 (by decide) fun i j => by
    obtain ⟨m, hm⟩ := hscale i j
    exact ⟨m, by push_cast; linarith⟩
  letI := Classical.decEq E
  have hcut_eq (U : Finset V) : 3 * cutWeight y U = ((border g U).card : ℝ) := by
    rw [hy, graphPoint_cut, ← card_border_eq_boundary]
    push_cast
    ring
  obtain ⟨L, hL, hcost⟩ := two_spare_tours (g := g) r (evenState_of_deg_six hdeg)
    (fun U hn hu => by
      have h := h4 U hn hu
      rw [hcut_eq U] at h
      exact_mod_cast h)
    T ht
    (fun U hcard => hit U (by rw [hcut_eq U, hcard]; norm_num))
  refine ⟨L, hL, fun c hcs hcz hct => ?_⟩
  have hobj : 3 * objective c y = ∑ e, c (g e).1 (g e).2 := by
    rw [hy, graphPoint_cost 6 g c hcs]
    push_cast
    ring
  rw [hobj]
  exact hcost c hcs hcz hct

#print axioms six_regular_pair

end
end RailBridge.Uniform

/-!
# Half-integral support and cut bounds

For a tour `y` in the support of a half-integral point `x`, each entry satisfies `y i j ≤ 2 * x i j`.
Thus `4 * x i j - y i j` is a natural number.
Each cut satisfies `cutWeight y U ≤ 2 * cutWeight x U`.
-/

namespace RailBridge.Uniform
open Finset TSPRealTours

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U : Finset V}

open FractionalCuts

variable {x y : V → V → ℝ}

private lemma entry_le_two_mul {r : V} (hx : SubtourFeasible x) (hy : y ∈ TourHull.points r)
    (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = (m : ℝ))
    (hs : ∀ i j, y i j ≠ 0 → 0 < x i j) (i j : V) :
    y i j ≤ 2 * x i j := by
  rcases hy.2.1 i j with h0 | h1
  · linarith [hx.nonneg i j]
  · obtain ⟨m, hm⟩ := hh i j
    have hpos : 0 < x i j := hs i j (by rw [h1]; exact one_ne_zero)
    have hm1 : 1 ≤ m := Nat.succ_le_of_lt (Nat.cast_pos.mp (by linarith : (0 : ℝ) < (m : ℝ)))
    have hmR : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
    linarith

/-- For a tour `y` in the support of a half-integral subtour point `x`, each value
`4 * x i j - y i j` is a natural number and `cutWeight y U ≤ 2 * cutWeight x U`. -/
theorem support_residual {r : V} (hx : SubtourFeasible x) (hy : y ∈ TourHull.points r)
    (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = (m : ℝ))
    (hs : ∀ i j, y i j ≠ 0 → 0 < x i j) :
    (∀ i j, ∃ m : ℕ, 4 * x i j - y i j = (m : ℝ)) ∧
      ∀ U : Finset V, cutWeight y U ≤ 2 * cutWeight x U := by
  have hle : ∀ i j, y i j ≤ 2 * x i j := entry_le_two_mul hx hy hh hs
  refine ⟨fun i j => ?_, fun U => ?_⟩
  · obtain ⟨m, hm⟩ := hh i j
    rcases hy.2.1 i j with h0 | h1
    · refine ⟨2 * m, ?_⟩
      push_cast
      linarith
    · have hm1 : 1 ≤ m := by
        have : (1 : ℝ) ≤ (m : ℝ) := by linarith [hle i j]
        exact_mod_cast this
      refine ⟨2 * m - 1, ?_⟩
      rw [Nat.cast_sub (by omega)]
      push_cast
      linarith
  · simp only [cutWeight, crossWeight, mul_sum]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => hle i j

end
end RailBridge.Uniform

#print axioms RailBridge.Uniform.support_residual

/-!
# Three tours with a prescribed first tour

The first tour and the subtour point determine the remaining integer edge counts.
A partition into two even connected graphs gives the other two tours.
All three tours are independent of the metric.
-/

namespace RailBridge.Uniform
open Finset TSPRealTours

noncomputable section

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {g : E → V × V} {X D : Finset E} {U : Finset V}

open FractionalCuts

variable {x y : V → V → ℝ}

/-- After one specified tour, the other two share the remaining integer edge counts. -/
theorem quarter_first_tour [Nontrivial V] {r : V} (hx : SubtourFeasible x)
    (hy : y ∈ TourHull.points r)
    (hscale : ∀ i j, ∃ m : ℕ, 4 * x i j - y i j = (m : ℝ))
    (h4 : ∀ U : Finset V, U.Nonempty → U ≠ univ →
      4 ≤ 4 * cutWeight x U - cutWeight y U)
    (T : Finset V) (ht : T.card ≤ 3)
    (hit : ∀ U : Finset V, 4 * cutWeight x U - cutWeight y U = 4 → ∃ v ∈ U, v ∈ T) :
    ∃ L : Fin 3 → List V, (∀ i, IsTour r (L i)) ∧
      (∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → objective c y = pathCost c r (L 0) r) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j k, c i k ≤ c i j + c j k) →
        (∑ i, pathCost c r (L i) r) ≤ 4 * objective c x := by
  let z := fun i j => (4 * x i j - y i j) / 3
  have hs (i j : V) : z i j = z j i := by simp only [z, hx.symm i j, hy.1.symm i j]
  have hz (i : V) : z i i = 0 := by simp [z, hx.diag_zero, hy.1.diag_zero]
  have hr (i : V) : ∑ j, z i j = 2 := by
    simp only [z, ← sum_div, sum_sub_distrib, ← mul_sum, hx.row_sum, hy.1.row_sum]
    norm_num
  have hint (i j : V) : ∃ m : ℕ, 3 * z i j = (m : ℝ) := by
    obtain ⟨m, hm⟩ := hscale i j
    exact ⟨m, by rw [← hm]; dsimp [z]; ring⟩
  have hcut (U : Finset V) :
      3 * cutWeight z U = 4 * cutWeight x U - cutWeight y U := by
    simp only [cutWeight, crossWeight, z, ← sum_div, sum_sub_distrib, ← mul_sum]
    ring
  obtain ⟨l, hl, pl⟩ := hy.2.2
  obtain ⟨k, hk, pk⟩ := six_regular_pair r hs hz hr hint
    (fun U hn hu => by rw [hcut]; exact h4 U hn hu)
    T ht (fun U h => hit U ((hcut U).symm.trans h))
  refine ⟨![l, k true, k false], ?_, pl, fun c hsym hdiag htri => ?_⟩
  · intro i
    fin_cases i <;> simp [hl, hk]
  · have hpair := pk c hsym hdiag htri
    rw [Fintype.sum_bool] at hpair
    have hcost : 3 * objective c z = 4 * objective c x - objective c y := by
      simp only [objective, z, ← mul_div_assoc, mul_sub, mul_left_comm (c _ _) (4 : ℝ),
        ← sum_div, sum_sub_distrib, ← mul_sum]
      ring
    rw [Fin.sum_univ_three]
    dsimp
    linarith [pl c hsym]

/-- A support tour can cross a tight cut four times if the given set meets each such shore. -/
theorem half_first_tour [Nontrivial V] {r : V} (hx : SubtourFeasible x)
    (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = (m : ℝ))
    (hy : y ∈ TourHull.points r) (hs : ∀ i j, y i j ≠ 0 → 0 < x i j)
    (T : Finset V) (ht : T.card ≤ 3)
    (hit : ∀ U : Finset V, cutWeight x U = 2 → cutWeight y U = 4 → ∃ v ∈ U, v ∈ T) :
    ∃ L : Fin 3 → List V, (∀ i, IsTour r (L i)) ∧
      (∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → objective c y = pathCost c r (L 0) r) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j k, c i k ≤ c i j + c j k) →
        (∑ i, pathCost c r (L i) r) ≤ 4 * objective c x := by
  obtain ⟨hint, hle⟩ := support_residual hx hy hh hs
  refine quarter_first_tour hx hy hint ?_ T ht ?_
  · intro U hn hu
    linarith [hx.subtour U hn hu, hle U]
  · intro U h
    have hn : U.Nonempty := by
      by_contra he
      simp [not_nonempty_iff_eq_empty.mp he, cutWeight, crossWeight] at h
    have hu : U ≠ univ := by
      rintro rfl
      simp [cutWeight, crossWeight] at h
    have h2 : cutWeight x U = 2 := by linarith [hx.subtour U hn hu, hle U]
    exact hit U h2 (by linarith)

#print axioms quarter_first_tour
#print axioms half_first_tour

/-- When all tight cuts isolate one vertex, every support tour can be the first tour. -/
theorem atomic_first_tour [Nontrivial V] {r : V} (hx : SubtourFeasible x)
    (hh : ∀ i j, ∃ m : ℕ, 2 * x i j = (m : ℝ))
    (hy : y ∈ TourHull.points r) (hs : ∀ i j, y i j ≠ 0 → 0 < x i j)
    (ha : ∀ U, IsTightCut x U → U.card = 1 ∨ Uᶜ.card = 1) :
    ∃ L : Fin 3 → List V, (∀ i, IsTour r (L i)) ∧
      (∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → objective c y = pathCost c r (L 0) r) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j k, c i k ≤ c i j + c j k) →
        (∑ i, pathCost c r (L i) r) ≤ 4 * objective c x := by
  apply half_first_tour hx hh hy hs ∅ (by simp)
  intro U h2 h4
  have hn : U.Nonempty := by
    by_contra hem
    simp [not_nonempty_iff_eq_empty.mp hem, cutWeight, crossWeight] at h2
  have hu : U ≠ univ := by
    rintro rfl
    simp [cutWeight, crossWeight] at h2
  have hsingle (S : Finset V) (h : S.card = 1) : cutWeight y S = 2 := by
    obtain ⟨v, rfl⟩ := card_eq_one.mp h
    exact hy.1.degree_two v
  rcases ha U ⟨hn, hu, h2⟩ with h | h
  · linarith [hsingle _ h]
  · have he := hsingle _ h
    rw [cutWeight_compl hy.1.symm] at he
    linarith

#print axioms atomic_first_tour


end
end RailBridge.Uniform
