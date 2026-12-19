import PairCycle

/-!
# Pair-mean bound for quotient tours

This file gives an upper bound on `PairCycle.dpMinCost` from a quotient tour.
The proof uses `PairCycle.dpFixedStart` with start orientation `false`.
It uses the mean of the two DP states at each column.
Each step increases the state mean by the pair-mean edge cost plus the next rung cost, or less.
The first step and the last step add one more copy of the root rung cost, or less.
-/

namespace PairMeanCost

open scoped BigOperators

private theorem nonneg_of_metric {V : Type}
    (c : V × Bool → V × Bool → ℝ)
    (hsym : ∀ u v, c u v = c v u)
    (hzero : ∀ u, c u u = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w)
    (u v : V × Bool) : 0 ≤ c u v := by
  linarith [hzero u, htri u v u, hsym v u]

private theorem dpStep_mean_le {V : Type}
    (c : V × Bool → V × Bool → ℝ)
    (hsym : ∀ u v, c u v = c v u)
    (d : V → V → ℝ)
    (hd : ∀ i j, d i j =
      min ((c (i, false) (j, false) + c (i, true) (j, true)) / 2)
          ((c (i, false) (j, true) + c (i, true) (j, false)) / 2))
    (u v : V) (st : ℝ × ℝ) :
    ((PairCycle.dpStep c u v st).1 + (PairCycle.dpStep c u v st).2) / 2 ≤
      (st.1 + st.2) / 2 + d u v + c (v, false) (v, true) := by
  have hvr : c (v, true) (v, false) = c (v, false) (v, true) := hsym _ _
  have h1l : (PairCycle.dpStep c u v st).1 ≤
      st.1 + c (u, true) (v, false) + c (v, false) (v, true) :=
    add_le_add_right (min_le_left _ _) _
  have h1r : (PairCycle.dpStep c u v st).1 ≤
      st.2 + c (u, false) (v, false) + c (v, false) (v, true) :=
    add_le_add_right (min_le_right _ _) _
  have h2l : (PairCycle.dpStep c u v st).2 ≤
      st.1 + c (u, true) (v, true) + c (v, false) (v, true) := by
    rw [← hvr]
    exact add_le_add_right (min_le_left _ _) _
  have h2r : (PairCycle.dpStep c u v st).2 ≤
      st.2 + c (u, false) (v, true) + c (v, false) (v, true) := by
    rw [← hvr]
    exact add_le_add_right (min_le_right _ _) _
  rw [hd u v]
  rcases min_cases ((c (u, false) (v, false) + c (u, true) (v, true)) / 2)
    ((c (u, false) (v, true) + c (u, true) (v, false)) / 2) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin]; linarith
  · rw [hmin]; linarith

private theorem dpFold_mean_le {V : Type}
    (c : V × Bool → V × Bool → ℝ)
    (hsym : ∀ u v, c u v = c v u)
    (d : V → V → ℝ)
    (hd : ∀ i j, d i j =
      min ((c (i, false) (j, false) + c (i, true) (j, true)) / 2)
          ((c (i, false) (j, true) + c (i, true) (j, false)) / 2))
    (r u : V) (st : ℝ × ℝ) (tail : List V) :
    let res := PairCycle.dpFold c u st tail
    (res.2.1 + res.2.2) / 2 + d res.1 r ≤
      (st.1 + st.2) / 2 + TSPRealTours.pathCost d u tail r +
        (tail.map fun i => c (i, false) (i, true)).sum := by
  induction tail generalizing u st with
  | nil =>
    simp [PairCycle.dpFold, TSPRealTours.pathCost]
  | cons v vs ih =>
    simp only [PairCycle.dpFold, List.foldl_cons, TSPRealTours.pathCost,
      List.map_cons, List.sum_cons]
    have hrec := ih v (PairCycle.dpStep c u v st)
    have hstep := dpStep_mean_le c hsym d hd u v st
    dsimp only [PairCycle.dpFold] at hrec
    linarith

private theorem open_edge_mean_le {V : Type}
    (c : V × Bool → V × Bool → ℝ)
    (hsym : ∀ u v, c u v = c v u)
    (htri : ∀ u v w, c u w ≤ c u v + c v w)
    (d : V → V → ℝ)
    (hd : ∀ i j, d i j =
      min ((c (i, false) (j, false) + c (i, true) (j, true)) / 2)
          ((c (i, false) (j, true) + c (i, true) (j, false)) / 2))
    (r j : V) :
    (c (r, true) (j, false) + c (r, true) (j, true)) / 2 ≤
      d r j + c (r, false) (r, true) / 2 := by
  have hr : c (r, true) (r, false) = c (r, false) (r, true) := hsym _ _
  have ht1 : c (r, true) (j, false) ≤ c (r, false) (r, true) + c (r, false) (j, false) := by
    linarith [htri (r, true) (r, false) (j, false), hr]
  have ht2 : c (r, true) (j, true) ≤ c (r, false) (r, true) + c (r, false) (j, true) := by
    linarith [htri (r, true) (r, false) (j, true), hr]
  rw [hd r j]
  rcases min_cases ((c (r, false) (j, false) + c (r, true) (j, true)) / 2)
    ((c (r, false) (j, true) + c (r, true) (j, false)) / 2) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin]; linarith
  · rw [hmin]; linarith

private theorem close_edge_mean_le {V : Type}
    (c : V × Bool → V × Bool → ℝ)
    (hsym : ∀ u v, c u v = c v u)
    (htri : ∀ u v w, c u w ≤ c u v + c v w)
    (d : V → V → ℝ)
    (hd : ∀ i j, d i j =
      min ((c (i, false) (j, false) + c (i, true) (j, true)) / 2)
          ((c (i, false) (j, true) + c (i, true) (j, false)) / 2))
    (u r : V) :
    (c (u, true) (r, false) + c (u, false) (r, false)) / 2 ≤
      d u r + c (r, false) (r, true) / 2 := by
  have hr : c (r, true) (r, false) = c (r, false) (r, true) := hsym _ _
  have ht1 : c (u, true) (r, false) ≤ c (u, true) (r, true) + c (r, false) (r, true) := by
    linarith [htri (u, true) (r, true) (r, false), hr]
  have ht2 : c (u, false) (r, false) ≤ c (u, false) (r, true) + c (r, false) (r, true) := by
    linarith [htri (u, false) (r, true) (r, false), hr]
  rw [hd u r]
  rcases min_cases ((c (u, false) (r, false) + c (u, true) (r, true)) / 2)
    ((c (u, false) (r, true) + c (u, true) (r, false)) / 2) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin]; linarith
  · rw [hmin]; linarith

/-- `PairCycle.dpMinCost` is at most the quotient path cost
plus the rung sum and one more copy of the root rung cost. -/
theorem dpMinCost_le_pathCost {V : Type}
    (c : V × Bool → V × Bool → ℝ)
    (hsym : ∀ u v, c u v = c v u)
    (hzero : ∀ u, c u u = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w)
    (d : V → V → ℝ)
    (hd : ∀ i j, d i j =
      min ((c (i, false) (j, false) + c (i, true) (j, true)) / 2)
          ((c (i, false) (j, true) + c (i, true) (j, false)) / 2))
    (r : V) (l : List V) :
    PairCycle.dpMinCost c r l ≤
      TSPRealTours.pathCost d r l r +
        ((r :: l).map fun i => c (i, false) (i, true)).sum +
        c (r, false) (r, true) := by
  have hmin : PairCycle.dpMinCost c r l ≤ PairCycle.dpFixedStart c r l false :=
    min_le_left _ _
  refine hmin.trans ?_
  cases l with
  | nil =>
    simp only [PairCycle.dpFixedStart, Bool.not_false, TSPRealTours.pathCost,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hr : c (r, true) (r, false) = c (r, false) (r, true) := hsym _ _
    have hd0 : 0 ≤ d r r := by
      rw [hd r r]
      exact le_min
        (by linarith [nonneg_of_metric c hsym hzero htri (r, false) (r, false),
          nonneg_of_metric c hsym hzero htri (r, true) (r, true)])
        (by linarith [nonneg_of_metric c hsym hzero htri (r, false) (r, true),
          nonneg_of_metric c hsym hzero htri (r, true) (r, false)])
    linarith
  | cons j tail =>
    simp only [PairCycle.dpFixedStart, Bool.not_false, TSPRealTours.pathCost,
      List.map_cons, List.sum_cons]
    set base := c (r, false) (r, true)
    set initF := base + c (r, true) (j, false) + c (j, false) (j, true)
    set initT := base + c (r, true) (j, true) + c (j, true) (j, false)
    set res := PairCycle.dpFold c j (initF, initT) tail
    have havg : min (res.2.1 + c (res.1, true) (r, false))
        (res.2.2 + c (res.1, false) (r, false)) ≤
        (res.2.1 + res.2.2) / 2 +
          (c (res.1, true) (r, false) + c (res.1, false) (r, false)) / 2 := by
      linarith [min_le_left (res.2.1 + c (res.1, true) (r, false))
        (res.2.2 + c (res.1, false) (r, false)),
        min_le_right (res.2.1 + c (res.1, true) (r, false))
        (res.2.2 + c (res.1, false) (r, false))]
    have hclose := close_edge_mean_le c hsym htri d hd res.1 r
    have hfold := dpFold_mean_le c hsym d hd r j (initF, initT) tail
    dsimp only at hfold
    have hopen := open_edge_mean_le c hsym htri d hd r j
    have hjr : c (j, true) (j, false) = c (j, false) (j, true) := hsym _ _
    have hinit : (initF + initT) / 2 =
        base + (c (r, true) (j, false) + c (r, true) (j, true)) / 2 +
          c (j, false) (j, true) := by
      dsimp only [initF, initT]
      linarith [hjr]
    linarith

/-- Each quotient tour on a finite type gives a tour on `V × Bool`.
Its cost is at most the quotient tour cost
plus all rung costs and one more copy of the root rung cost. -/
theorem exists_tour_of_quotient_tour {V : Type} [Fintype V]
    (c : V × Bool → V × Bool → ℝ)
    (hsym : ∀ u v, c u v = c v u)
    (hzero : ∀ u, c u u = 0)
    (htri : ∀ u v w, c u w ≤ c u v + c v w)
    (d : V → V → ℝ)
    (hd : ∀ i j, d i j =
      min ((c (i, false) (j, false) + c (i, true) (j, true)) / 2)
          ((c (i, false) (j, true) + c (i, true) (j, false)) / 2))
    (r : V) (l : List V) (ht : TSPRealTours.IsTour r l) :
    ∃ s : V × Bool, ∃ t : List (V × Bool),
      TSPRealTours.IsTour s t ∧
        TSPRealTours.pathCost c s t s ≤
          TSPRealTours.pathCost d r l r +
            (∑ i : V, c (i, false) (i, true)) +
            c (r, false) (r, true) := by
  classical
  have hnodup : (r :: l).Nodup := List.nodup_cons.mpr ⟨ht.2.1, ht.1⟩
  have hmem : ∀ i : V, i ∈ r :: l := fun i => List.mem_cons.mpr (ht.2.2 i)
  have hord : PairCycle.IsColumnOrder (r :: l) :=
    ⟨List.cons_ne_nil r l, hnodup, hmem⟩
  let w := PairCycle.dpSolve c r l
  refine ⟨w.anchor r, w.tail r l, PairCycle.dpSolve_witness_isTour c r l hord, ?_⟩
  rw [PairCycle.dpSolve_witness_pathCost c r l]
  have hsum : ((r :: l).map fun i => c (i, false) (i, true)).sum =
      ∑ i : V, c (i, false) (i, true) := by
    have hfin : (r :: l).toFinset = Finset.univ := by
      ext i
      simp [ht.2.2 i]
    rw [← hfin, List.sum_toFinset _ hnodup]
  rw [← hsum]
  exact dpMinCost_le_pathCost c hsym hzero htri d hd r l

#print axioms dpMinCost_le_pathCost
#print axioms exists_tour_of_quotient_tour

end PairMeanCost
