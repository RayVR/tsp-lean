import LocalHyperbolic

/-!
Tour-level sharpness for the local exchange margin at equality `h + 2 * e = H`.

Six cities give a finite metric that obeys the strong triangle inequality with slack `1`.
The cut separates two outer cities from four inner cities.
Vertex potentials give `3` to each outer city and `1` to each inner city.
Each selected edge of the tour `b1, a, b2, b3, a', b4` is tight for these potentials.
Thus this tour is optimal and crosses the cut four times at equality `2 + 2 * 1 = 4`.
A general family with `k` outer cities and `2 * k` inner cities gives `2 * k` crossings.
-/

namespace HyperbolicSharp
open TSPRealTours SelectedCutTours GaugeUltrametricCut LocalHyperbolic
open scoped BigOperators

section PotentialBound

variable {V : Type*}

private theorem pathCost_nonneg (c : V → V → ℝ) (h0 : ∀ u v, 0 ≤ c u v)
    (x : V) (xs : List V) (z : V) :
    0 ≤ pathCost c x xs z := by
  induction xs generalizing x with
  | nil =>
    exact h0 x z
  | cons y ys ih =>
    simp only [pathCost]
    exact add_nonneg (h0 x y) (ih y)

private theorem pathCost_eq_of_arcs (c d : V → V → ℝ) (x : V) (xs : List V) (z : V)
    (h : ∀ e ∈ arcs x xs z, c e.1 e.2 = d e.1 e.2) :
    pathCost c x xs z = pathCost d x xs z := by
  induction xs generalizing x with
  | nil =>
    exact h (x, z) (by simp)
  | cons y ys ih =>
    simp only [pathCost]
    rw [h (x, y) (by simp), ih y (fun e he => h e (by simp [he]))]

/-- A valid vertex potential gives a lower bound on the cost of each tour. -/
theorem tour_potential_lower_bound [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (p : V → ℝ)
    (hvalid : ∀ u v, u ≠ v → p u + p v ≤ c u v)
    (r : V) (hne : ∃ v, v ≠ r) (l : List V) (hl : IsTour r l) :
    2 * ∑ v : V, p v ≤ pathCost c r l r := by
  obtain ⟨v, hvr⟩ := hne
  let q := reweightOffDiag c (fun x => -p x)
  have hq0 : ∀ x y, 0 ≤ q x y := by
    intro x y
    by_cases hxy : x = y
    · simp [q, reweightOffDiag, hxy]
    · simp only [q, reweightOffDiag, if_neg hxy, reweight]
      linarith only [hvalid x y hxy]
  have hpath0 : 0 ≤ pathCost q r l r := pathCost_nonneg q hq0 r l r
  have hoff : pathCost q r l r = pathCost (reweight c (fun x => -p x)) r l r :=
    GaugeUltrametricCut.pathCost_reweightOffDiag c (fun x => -p x) r ⟨v, hvr⟩ l hl
  have hrew : reweight c (fun x => -p x) = fun x y => c x y - (p x + p y) := by
    funext x y
    simp only [reweight]
    ring
  have hpot : pathCost (fun x y => p x + p y) r l r = 2 * ∑ x : V, p x :=
    TSPRealTours.tourCost_of_potential (fun x y => p x + p y) p
      (fun _ _ _ => rfl) r v hvr.symm l hl
  rw [hoff, hrew, TSPRealTours.pathCost_sub, hpot] at hpath0
  linarith only [hpath0]

/-- A tour with all edges tight for a valid vertex potential is optimal. -/
theorem tour_optimal_of_tight_potential [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (p : V → ℝ)
    (hvalid : ∀ u v, u ≠ v → p u + p v ≤ c u v)
    (r : V) (hne : ∃ v, v ≠ r) (tour : List V) (ht : IsTour r tour)
    (htight : ∀ e ∈ arcs r tour r, c e.1 e.2 = p e.1 + p e.2) :
    pathCost c r tour r = 2 * ∑ v : V, p v ∧
    ∀ l : List V, IsTour r l → pathCost c r tour r ≤ pathCost c r l r := by
  obtain ⟨v, hvr⟩ := hne
  have hcost : pathCost c r tour r = 2 * ∑ x : V, p x := by
    rw [pathCost_eq_of_arcs c (fun x y => p x + p y) r tour r htight]
    exact TSPRealTours.tourCost_of_potential (fun x y => p x + p y) p
      (fun _ _ _ => rfl) r v hvr.symm tour ht
  refine ⟨hcost, fun l hl => ?_⟩
  rw [hcost]
  exact tour_potential_lower_bound c p hvalid r ⟨v, hvr⟩ l hl

end PotentialBound

section Family

/-- Vertex set with `k` outer cities and `2 * k` inner cities. -/
abbrev FamilyCity (k : ℕ) := Fin k ⊕ (Fin k × Bool)

/-- Outer city with index `i`. -/
abbrev outside {k : ℕ} (i : Fin k) : FamilyCity k := Sum.inl i

/-- First inner neighbor of outer city `i`. -/
abbrev insideFirst {k : ℕ} (i : Fin k) : FamilyCity k := Sum.inr (i, false)

/-- Second inner neighbor of outer city `i`. -/
abbrev insideSecond {k : ℕ} (i : Fin k) : FamilyCity k := Sum.inr (i, true)

/-- The cut selects all inner cities. -/
def familyCut {k : ℕ} : FamilyCity k → Bool
  | Sum.inl _ => false
  | Sum.inr _ => true

/-- Symmetric distance table on `FamilyCity k` at equality `H = h + 2 * e`. -/
def familyCost {k : ℕ} (h e : ℝ) (u v : FamilyCity k) : ℝ :=
  if u = v then 0
  else
    match u, v with
    | Sum.inl _, Sum.inl _ => h + 4 * e
    | Sum.inr _, Sum.inr _ => h
    | Sum.inl i, Sum.inr (j, _) => if i = j then h + 2 * e else h + 3 * e
    | Sum.inr (j, _), Sum.inl i => if i = j then h + 2 * e else h + 3 * e

/-- The potential is `h / 2 + 2 * e` for outer cities and `h / 2` for inner cities. -/
noncomputable def familyPotential {k : ℕ} (h e : ℝ) : FamilyCity k → ℝ
  | Sum.inl _ => h / 2 + 2 * e
  | Sum.inr _ => h / 2

/-- Tour segment for outer city `i` and its two inner neighbors. -/
def familyBlock {k : ℕ} (i : Fin k) : List (FamilyCity k) :=
  [insideFirst i, outside i, insideSecond i]

/-- Optimal tour tail anchored at `insideFirst 0` on `FamilyCity (m + 1)`. -/
def familyTour (m : ℕ) : List (FamilyCity (m + 1)) :=
  [outside 0, insideSecond 0] ++ ((List.finRange m).map Fin.succ).flatMap familyBlock

theorem familyCity_card (k : ℕ) : Fintype.card (FamilyCity k) = 3 * k := by
  simp [FamilyCity]
  ring

theorem familyCity_outside_card (k : ℕ) :
    ((Finset.univ : Finset (FamilyCity k)).filter (fun v => familyCut v = false)).card = k := by
  have h :
      (Finset.univ : Finset (FamilyCity k)).filter (fun v => familyCut v = false) =
        (Finset.univ : Finset (Fin k)).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext v
    cases v with
    | inl i => simp [familyCut]
    | inr p => simp [familyCut]
  rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem familyCity_inside_card (k : ℕ) :
    ((Finset.univ : Finset (FamilyCity k)).filter (fun v => familyCut v = true)).card = 2 * k := by
  have h :
      (Finset.univ : Finset (FamilyCity k)).filter (fun v => familyCut v = true) =
        (Finset.univ : Finset (Fin k × Bool)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext v
    cases v with
    | inl i => simp [familyCut]
    | inr p => simp [familyCut]
  rw [h, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

theorem familyCost_diag {k : ℕ} (h e : ℝ) (u : FamilyCity k) :
    familyCost h e u u = 0 := by
  simp [familyCost]

theorem familyCost_symm {k : ℕ} (h e : ℝ) (u v : FamilyCity k) :
    familyCost h e u v = familyCost h e v u := by
  by_cases huv : u = v
  · subst v
    rfl
  · have hvu : v ≠ u := Ne.symm huv
    cases u with
    | inl i =>
      cases v with
      | inl j => simp [familyCost, huv, hvu]
      | inr p =>
        rcases p with ⟨j, b⟩
        simp [familyCost, huv, hvu]
    | inr p =>
      rcases p with ⟨i, b⟩
      cases v with
      | inl j => simp [familyCost, huv, hvu]
      | inr q =>
        rcases q with ⟨j, c⟩
        simp [familyCost, huv, hvu]

theorem familyCost_nonneg {k : ℕ} {h e : ℝ} (hh : 0 ≤ h) (he : 0 ≤ e)
    (u v : FamilyCity k) :
    0 ≤ familyCost h e u v := by
  by_cases huv : u = v
  · simp [familyCost, huv]
  · cases u with
    | inl i =>
      cases v with
      | inl j =>
        simp only [familyCost, if_neg huv]
        linarith only [hh, he]
      | inr p =>
        rcases p with ⟨j, b⟩
        simp only [familyCost, if_neg huv]
        split_ifs <;> linarith only [hh, he]
    | inr p =>
      rcases p with ⟨i, b⟩
      cases v with
      | inl j =>
        simp only [familyCost, if_neg huv]
        split_ifs <;> linarith only [hh, he]
      | inr q =>
        simp only [familyCost, if_neg huv]
        exact hh

private theorem familyCost_cross_bounds {k : ℕ} (h : ℝ) {e : ℝ} (he : 0 ≤ e)
    (i j : Fin k) (b : Bool) :
    h + 2 * e ≤ familyCost h e (Sum.inl i) (Sum.inr (j, b)) ∧
    familyCost h e (Sum.inl i) (Sum.inr (j, b)) ≤ h + 3 * e := by
  simp only [familyCost, reduceCtorEq, ↓reduceIte]
  split_ifs <;> constructor <;> linarith only [he]

private theorem familyCost_cross_bounds' {k : ℕ} (h : ℝ) {e : ℝ} (he : 0 ≤ e)
    (i j : Fin k) (b : Bool) :
    h + 2 * e ≤ familyCost h e (Sum.inr (j, b)) (Sum.inl i) ∧
    familyCost h e (Sum.inr (j, b)) (Sum.inl i) ≤ h + 3 * e := by
  rw [familyCost_symm]
  exact familyCost_cross_bounds h he i j b

/-- `familyCost` obeys the triangle inequality when `0 ≤ e` and `e ≤ h`. -/
theorem familyCost_triangle {k : ℕ} {h e : ℝ} (he : 0 ≤ e) (heh : e ≤ h)
    (x y z : FamilyCity k) :
    familyCost h e x z ≤ familyCost h e x y + familyCost h e y z := by
  have hh : 0 ≤ h := le_trans he heh
  by_cases hxz : x = z
  · subst z
    rw [familyCost_diag]
    exact add_nonneg (familyCost_nonneg hh he x y) (familyCost_nonneg hh he y x)
  by_cases hxy : x = y
  · subst y
    rw [familyCost_diag, zero_add]
  by_cases hyz : y = z
  · subst z
    rw [familyCost_diag, add_zero]
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      cases z with
      | inl l =>
        simp only [familyCost, if_neg hxz, if_neg hxy, if_neg hyz]
        linarith only [hh, he]
      | inr p =>
        rcases p with ⟨l, b⟩
        have h1 := (familyCost_cross_bounds h he i l b).2
        have h2 := (familyCost_cross_bounds h he j l b).1
        have h3 : familyCost h e (Sum.inl i) (Sum.inl j) = h + 4 * e := by
          simp [familyCost, hxy]
        linarith only [h1, h2, h3, hh, he]
    | inr p =>
      rcases p with ⟨j, b⟩
      cases z with
      | inl l =>
        have h1 := (familyCost_cross_bounds h he i j b).1
        have h2 := (familyCost_cross_bounds' h he l j b).1
        have h3 : familyCost h e (Sum.inl i) (Sum.inl l) = h + 4 * e := by
          simp [familyCost, hxz]
        linarith only [h1, h2, h3, hh]
      | inr q =>
        rcases q with ⟨l, c⟩
        have h1 := (familyCost_cross_bounds h he i l c).2
        have h2 := (familyCost_cross_bounds h he i j b).1
        have h3 : familyCost h e (Sum.inr (j, b)) (Sum.inr (l, c)) = h := by
          simp [familyCost, hyz]
        linarith only [h1, h2, h3, heh]
  | inr p =>
    rcases p with ⟨i, b⟩
    cases y with
    | inl j =>
      cases z with
      | inl l =>
        have h1 := (familyCost_cross_bounds' h he l i b).2
        have h2 := (familyCost_cross_bounds' h he j i b).1
        have h3 : familyCost h e (Sum.inl j) (Sum.inl l) = h + 4 * e := by
          simp [familyCost, hyz]
        linarith only [h1, h2, h3, hh, he]
      | inr q =>
        rcases q with ⟨l, c⟩
        have h1 := (familyCost_cross_bounds' h he j i b).1
        have h2 := (familyCost_cross_bounds h he j l c).1
        have h3 : familyCost h e (Sum.inr (i, b)) (Sum.inr (l, c)) = h := by
          simp [familyCost, hxz]
        linarith only [h1, h2, h3, hh, he]
    | inr q =>
      rcases q with ⟨j, c⟩
      cases z with
      | inl l =>
        have h1 := (familyCost_cross_bounds' h he l i b).2
        have h2 := (familyCost_cross_bounds' h he l j c).1
        have h3 : familyCost h e (Sum.inr (i, b)) (Sum.inr (j, c)) = h := by
          simp [familyCost, hxy]
        linarith only [h1, h2, h3, heh]
      | inr r =>
        rcases r with ⟨l, d⟩
        simp only [familyCost, if_neg hxz, if_neg hxy, if_neg hyz]
        linarith only [hh]

/-- `familyCost` obeys the strong triangle inequality with slack `e`. -/
theorem familyCost_approx_ultrametric {k : ℕ} {h e : ℝ} (hh : 0 ≤ h) (he : 0 ≤ e)
    (x y z : FamilyCity k) :
    familyCost h e x z ≤ max (familyCost h e x y) (familyCost h e y z) + e := by
  by_cases hxz : x = z
  · subst z
    rw [familyCost_diag]
    have h0 := familyCost_nonneg hh he x y
    exact le_trans h0 (le_trans (le_max_left _ _) (by linarith only [he]))
  by_cases hxy : x = y
  · subst y
    exact le_trans (le_max_right _ _) (by linarith only [he])
  by_cases hyz : y = z
  · subst z
    exact le_trans (le_max_left _ _) (by linarith only [he])
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      cases z with
      | inl l =>
        have h1 : familyCost h e (Sum.inl i) (Sum.inl l) = h + 4 * e := by
          simp [familyCost, hxz]
        have h2 : familyCost h e (Sum.inl i) (Sum.inl j) = h + 4 * e := by
          simp [familyCost, hxy]
        rw [h1]
        exact le_trans (by linarith only [h2, he]) (add_le_add_right (le_max_left _ _) e)
      | inr p =>
        rcases p with ⟨l, b⟩
        have h1 := (familyCost_cross_bounds h he i l b).2
        have h2 : familyCost h e (Sum.inl i) (Sum.inl j) = h + 4 * e := by
          simp [familyCost, hxy]
        exact le_trans (by linarith only [h1, h2, he]) (add_le_add_right (le_max_left _ _) e)
    | inr p =>
      rcases p with ⟨j, b⟩
      cases z with
      | inl l =>
        have hil : i ≠ l := fun heq => hxz (congrArg Sum.inl heq)
        have hxz' : familyCost h e (Sum.inl i) (Sum.inl l) = h + 4 * e := by
          simp [familyCost, hxz]
        by_cases hij : i = j
        · have hlj : l ≠ j := fun heq => hil (hij.trans heq.symm)
          have hyz' : familyCost h e (Sum.inr (j, b)) (Sum.inl l) = h + 3 * e := by
            simp [familyCost, hlj]
          exact le_trans (by linarith only [hxz', hyz'])
            (add_le_add_right (le_max_right _ _) e)
        · have hxy' : familyCost h e (Sum.inl i) (Sum.inr (j, b)) = h + 3 * e := by
            simp [familyCost, hij]
          exact le_trans (by linarith only [hxz', hxy'])
            (add_le_add_right (le_max_left _ _) e)
      | inr q =>
        rcases q with ⟨l, c⟩
        have h1 := (familyCost_cross_bounds h he i l c).2
        have h2 := (familyCost_cross_bounds h he i j b).1
        exact le_trans (by linarith only [h1, h2]) (add_le_add_right (le_max_left _ _) e)
  | inr p =>
    rcases p with ⟨i, b⟩
    cases y with
    | inl j =>
      cases z with
      | inl l =>
        have h1 := (familyCost_cross_bounds' h he l i b).2
        have h2 : familyCost h e (Sum.inl j) (Sum.inl l) = h + 4 * e := by
          simp [familyCost, hyz]
        exact le_trans (by linarith only [h1, h2, he]) (add_le_add_right (le_max_right _ _) e)
      | inr q =>
        rcases q with ⟨l, c⟩
        have h1 : familyCost h e (Sum.inr (i, b)) (Sum.inr (l, c)) = h := by
          simp [familyCost, hxz]
        have h2 := (familyCost_cross_bounds' h he j i b).1
        exact le_trans (by linarith only [h1, h2, he]) (add_le_add_right (le_max_left _ _) e)
    | inr q =>
      rcases q with ⟨j, c⟩
      cases z with
      | inl l =>
        have h1 := (familyCost_cross_bounds' h he l i b).2
        have h2 := (familyCost_cross_bounds' h he l j c).1
        exact le_trans (by linarith only [h1, h2]) (add_le_add_right (le_max_right _ _) e)
      | inr r =>
        rcases r with ⟨l, d⟩
        have h1 : familyCost h e (Sum.inr (i, b)) (Sum.inr (l, d)) = h := by
          simp [familyCost, hxz]
        have h2 : familyCost h e (Sum.inr (i, b)) (Sum.inr (j, c)) = h := by
          simp [familyCost, hxy]
        exact le_trans (by linarith only [h1, h2, he]) (add_le_add_right (le_max_left _ _) e)

theorem familyCost_inside_le {k : ℕ} {h e : ℝ} (hh : 0 ≤ h) {u v : FamilyCity k}
    (hu : familyCut u = true) (hv : familyCut v = true) :
    familyCost h e u v ≤ h := by
  cases u with
  | inl _ => simp [familyCut] at hu
  | inr p =>
    cases v with
    | inl _ => simp [familyCut] at hv
    | inr q =>
      by_cases hpq : Sum.inr p = (Sum.inr q : FamilyCity k)
      · rw [hpq, familyCost_diag]
        exact hh
      · simp [familyCost, hpq]

theorem familyCost_cross_ge {k : ℕ} {h e : ℝ} (he : 0 ≤ e) {u v : FamilyCity k}
    (hu : familyCut u = false) (hv : familyCut v = true) :
    h + 2 * e ≤ familyCost h e u v := by
  cases u with
  | inl i =>
    cases v with
    | inl _ => simp [familyCut] at hv
    | inr p =>
      rcases p with ⟨j, b⟩
      exact (familyCost_cross_bounds h he i j b).1
  | inr _ => simp [familyCut] at hu

theorem familyPotential_valid {k : ℕ} {h e : ℝ} (he : 0 ≤ e)
    (u v : FamilyCity k) (huv : u ≠ v) :
    familyPotential h e u + familyPotential h e v ≤ familyCost h e u v := by
  cases u with
  | inl i =>
    cases v with
    | inl j =>
      simp only [familyPotential, familyCost, if_neg huv]
      linarith
    | inr p =>
      rcases p with ⟨j, b⟩
      have hlo := (familyCost_cross_bounds h he i j b).1
      simp only [familyPotential]
      linarith only [hlo]
  | inr p =>
    rcases p with ⟨i, b⟩
    cases v with
    | inl j =>
      have hlo := (familyCost_cross_bounds' h he j i b).1
      simp only [familyPotential]
      linarith only [hlo]
    | inr q =>
      simp only [familyPotential, familyCost, if_neg huv]
      linarith

theorem familyPotential_sum (k : ℕ) (h e : ℝ) :
    2 * ∑ v : FamilyCity k, familyPotential h e v = (k : ℝ) * (3 * h + 4 * e) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [familyPotential, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- Lower bound on each tour of `FamilyCity (m + 1)` from `familyPotential`. -/
theorem familyCost_lower_bound (m : ℕ) {h e : ℝ} (he : 0 ≤ e)
    (r : FamilyCity (m + 1)) (l : List (FamilyCity (m + 1))) (hl : IsTour r l) :
    ((m + 1 : ℕ) : ℝ) * (3 * h + 4 * e) ≤ pathCost (familyCost h e) r l r := by
  have hne : ∃ v : FamilyCity (m + 1), v ≠ r := by
    cases r with
    | inl _ => exact ⟨insideFirst 0, by simp⟩
    | inr _ => exact ⟨outside 0, by simp⟩
  have hlb := tour_potential_lower_bound (familyCost h e) (familyPotential h e)
    (familyPotential_valid he) r hne l hl
  rw [familyPotential_sum] at hlb
  exact hlb

private theorem familyTour_cons (m : ℕ) :
    insideFirst (0 : Fin (m + 1)) :: familyTour m =
      (List.finRange (m + 1)).flatMap familyBlock := by
  simp only [familyTour, List.finRange_succ, List.flatMap_cons, familyBlock,
    List.cons_append, List.nil_append]

private theorem familyBlock_nodup {k : ℕ} (i : Fin k) : (familyBlock i).Nodup := by
  simp [familyBlock]

private theorem familyBlock_disjoint {k : ℕ} {i j : Fin k} (hij : i ≠ j) :
    List.Disjoint (familyBlock i) (familyBlock j) := by
  intro v hvi hvj
  simp only [familyBlock, List.mem_cons, List.not_mem_nil, or_false] at hvi hvj
  rcases hvi with rfl | rfl | rfl <;> rcases hvj with h | h | h
  all_goals simp [hij] at h

theorem familyTour_isTour (m : ℕ) :
    IsTour (insideFirst (0 : Fin (m + 1))) (familyTour m) := by
  have hnd : (insideFirst (0 : Fin (m + 1)) :: familyTour m).Nodup := by
    rw [familyTour_cons, List.nodup_flatMap]
    refine ⟨fun i _ => familyBlock_nodup i, ?_⟩
    exact (List.nodup_finRange (m + 1)).imp (fun {i j} hij => familyBlock_disjoint hij)
  have hmem : ∀ v : FamilyCity (m + 1), v ∈ insideFirst (0 : Fin (m + 1)) :: familyTour m := by
    intro v
    rw [familyTour_cons, List.mem_flatMap]
    cases v with
    | inl i =>
      exact ⟨i, List.mem_finRange i, by simp [familyBlock]⟩
    | inr p =>
      rcases p with ⟨i, b⟩
      cases b
      · exact ⟨i, List.mem_finRange i, by simp [familyBlock]⟩
      · exact ⟨i, List.mem_finRange i, by simp [familyBlock]⟩
  obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hnd
  exact ⟨htail, hnot, fun v => List.mem_cons.mp (hmem v)⟩

private theorem crossing_flatMap_block {k : ℕ} (is : List (Fin k))
    (x z : FamilyCity k) (hx : familyCut x = true) (hz : familyCut z = true) :
    crossing familyCut x (is.flatMap familyBlock) z = 2 * is.length := by
  induction is generalizing x with
  | nil =>
    simp [crossing, hx, hz]
  | cons i rest ih =>
    simp only [List.flatMap_cons, familyBlock, List.cons_append, List.nil_append, crossing,
      List.length_cons]
    have hcut1 : familyCut (insideFirst i) = true := rfl
    have hcut2 : familyCut (outside i) = false := rfl
    have hcut3 : familyCut (insideSecond i) = true := rfl
    rw [hx, hcut1, hcut2, hcut3, ih (insideSecond i) rfl]
    simp
    omega

theorem familyTour_crossing (m : ℕ) :
    crossing familyCut (insideFirst (0 : Fin (m + 1))) (familyTour m) (insideFirst 0) =
      2 * (m + 1) := by
  simp only [familyTour, List.cons_append, List.nil_append, crossing]
  have hcut1 : familyCut (insideFirst (0 : Fin (m + 1))) = true := rfl
  have hcut2 : familyCut (outside (0 : Fin (m + 1))) = false := rfl
  have hcut3 : familyCut (insideSecond (0 : Fin (m + 1))) = true := rfl
  rw [hcut1, hcut2, hcut3, crossing_flatMap_block _ (insideSecond 0) (insideFirst 0) rfl rfl]
  simp
  omega

private theorem tight_insideSecond_insideFirst {k : ℕ} (h e : ℝ) (j i : Fin k) :
    familyCost h e (insideSecond j) (insideFirst i) =
      familyPotential h e (insideSecond j) + familyPotential h e (insideFirst i) := by
  have hne : (insideSecond j : FamilyCity k) ≠ insideFirst i := by simp
  simp only [familyCost, if_neg hne, familyPotential]
  ring

private theorem tight_insideFirst_outside {k : ℕ} (h e : ℝ) (i : Fin k) :
    familyCost h e (insideFirst i) (outside i) =
      familyPotential h e (insideFirst i) + familyPotential h e (outside i) := by
  simp only [familyCost, reduceCtorEq, ↓reduceIte, familyPotential]
  ring

private theorem tight_outside_insideSecond {k : ℕ} (h e : ℝ) (i : Fin k) :
    familyCost h e (outside i) (insideSecond i) =
      familyPotential h e (outside i) + familyPotential h e (insideSecond i) := by
  simp only [familyCost, reduceCtorEq, ↓reduceIte, familyPotential]
  ring

private theorem arcs_flatMap_block_tight {k : ℕ} (h e : ℝ) (is : List (Fin k))
    (j z0 : Fin k) :
    ∀ arc ∈ arcs (insideSecond j) (is.flatMap familyBlock) (insideFirst z0),
      familyCost h e arc.1 arc.2 = familyPotential h e arc.1 + familyPotential h e arc.2 := by
  induction is generalizing j with
  | nil =>
    intro arc harc
    simp only [List.flatMap_nil, arcs_nil, List.mem_singleton] at harc
    subst harc
    exact tight_insideSecond_insideFirst h e j z0
  | cons i rest ih =>
    intro arc harc
    simp only [List.flatMap_cons, familyBlock, List.cons_append, List.nil_append,
      arcs_cons, List.mem_cons] at harc
    rcases harc with rfl | rfl | rfl | harc
    · exact tight_insideSecond_insideFirst h e j i
    · exact tight_insideFirst_outside h e i
    · exact tight_outside_insideSecond h e i
    · exact ih i arc harc

theorem familyTour_tight (m : ℕ) (h e : ℝ) :
    ∀ arc ∈ arcs (insideFirst (0 : Fin (m + 1))) (familyTour m) (insideFirst 0),
      familyCost h e arc.1 arc.2 = familyPotential h e arc.1 + familyPotential h e arc.2 := by
  intro arc harc
  simp only [familyTour, List.cons_append, List.nil_append, arcs_cons, List.mem_cons] at harc
  rcases harc with rfl | rfl | harc
  · exact tight_insideFirst_outside h e 0
  · exact tight_outside_insideSecond h e 0
  · exact arcs_flatMap_block_tight h e _ 0 0 arc harc

/-- `familyTour m` is optimal on `FamilyCity (m + 1)` with `2 * (m + 1)` cut crossings. -/
theorem familyTour_optimal (m : ℕ) {h e : ℝ} (he : 0 ≤ e) :
    IsTour (insideFirst (0 : Fin (m + 1))) (familyTour m) ∧
    crossing familyCut (insideFirst (0 : Fin (m + 1))) (familyTour m) (insideFirst 0) =
      2 * (m + 1) ∧
    pathCost (familyCost h e) (insideFirst (0 : Fin (m + 1))) (familyTour m) (insideFirst 0) =
      ((m + 1 : ℕ) : ℝ) * (3 * h + 4 * e) ∧
    ∀ l : List (FamilyCity (m + 1)), IsTour (insideFirst 0) l →
      pathCost (familyCost h e) (insideFirst 0) (familyTour m) (insideFirst 0) ≤
        pathCost (familyCost h e) (insideFirst 0) l (insideFirst 0) := by
  have ht := familyTour_isTour m
  have hne : ∃ v : FamilyCity (m + 1), v ≠ insideFirst 0 := ⟨outside 0, by simp⟩
  obtain ⟨hcost, hopt⟩ := tour_optimal_of_tight_potential (familyCost h e) (familyPotential h e)
    (familyPotential_valid he) (insideFirst 0) hne (familyTour m) ht (familyTour_tight m h e)
  rw [familyPotential_sum] at hcost
  exact ⟨ht, familyTour_crossing m, hcost, hopt⟩

end Family

section SixCities

/-- Six cities with outer cities `a`, `a'` and inner cities `b1` to `b4`. -/
abbrev SixCity := FamilyCity 2

/-- First outer city `a`. -/
abbrev a : SixCity := outside 0

/-- Second outer city `a'`. -/
abbrev a' : SixCity := outside 1

/-- First inner neighbor `b1` of `a`. -/
abbrev b1 : SixCity := insideFirst 0

/-- Second inner neighbor `b2` of `a`. -/
abbrev b2 : SixCity := insideSecond 0

/-- First inner neighbor `b3` of `a'`. -/
abbrev b3 : SixCity := insideFirst 1

/-- Second inner neighbor `b4` of `a'`. -/
abbrev b4 : SixCity := insideSecond 1

/-- The cut selects the four inner cities. -/
def sixCut : SixCity → Bool := familyCut

/-- Six-city metric with `h = 2`, `e = 1`, and `H = h + 2 * e = 4`. -/
def sixCost : SixCity → SixCity → ℝ := familyCost 2 1

/-- Outer cities have potential `3` and inner cities have potential `1`. -/
noncomputable def sixPotential : SixCity → ℝ := familyPotential 2 1

/-- Four-crossing tour `b1, a, b2, b3, a', b4` anchored at `b1`. -/
def sixTour : List SixCity := [a, b2, b3, a', b4]

private theorem sixTour_eq_familyTour : sixTour = familyTour 1 := rfl

theorem sixCity_card : Fintype.card SixCity = 6 := by
  simp [familyCity_card]

theorem sixCut_values :
    sixCut a = false ∧ sixCut a' = false ∧
    sixCut b1 = true ∧ sixCut b2 = true ∧ sixCut b3 = true ∧ sixCut b4 = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sixCost_diag (u : SixCity) : sixCost u u = 0 :=
  familyCost_diag 2 1 u

theorem sixCost_inside_distinct {u v : SixCity}
    (hu : sixCut u = true) (hv : sixCut v = true) (huv : u ≠ v) :
    sixCost u v = 2 := by
  cases u with
  | inl _ => simp [sixCut, familyCut] at hu
  | inr _ =>
    cases v with
    | inl _ => simp [sixCut, familyCut] at hv
    | inr _ => simp [sixCost, familyCost, huv]

theorem sixCost_outside_edge : sixCost a a' = 6 := by
  simp only [sixCost, familyCost, a, a', outside, Sum.inl.injEq]
  norm_num

theorem sixCost_preferred_cross :
    sixCost a b1 = 4 ∧ sixCost a b2 = 4 ∧ sixCost a' b3 = 4 ∧ sixCost a' b4 = 4 := by
  simp only [sixCost, familyCost, a, a', b1, b2, b3, b4, outside, insideFirst, insideSecond,
    reduceCtorEq, ↓reduceIte]
  norm_num

theorem sixCost_other_cross :
    sixCost a b3 = 5 ∧ sixCost a b4 = 5 ∧ sixCost a' b1 = 5 ∧ sixCost a' b2 = 5 := by
  simp only [sixCost, familyCost, a, a', b1, b2, b3, b4, outside, insideFirst, insideSecond,
    reduceCtorEq, ↓reduceIte]
  norm_num

theorem sixCost_symm (u v : SixCity) : sixCost u v = sixCost v u :=
  familyCost_symm 2 1 u v

theorem sixCost_nonneg (u v : SixCity) : 0 ≤ sixCost u v :=
  familyCost_nonneg (by norm_num) (by norm_num) u v

theorem sixCost_triangle (x y z : SixCity) :
    sixCost x z ≤ sixCost x y + sixCost y z :=
  familyCost_triangle (by norm_num) (by norm_num) x y z

theorem sixCost_approx_ultrametric (x y z : SixCity) :
    sixCost x z ≤ max (sixCost x y) (sixCost y z) + 1 :=
  familyCost_approx_ultrametric (by norm_num) (by norm_num) x y z

theorem sixCost_cut_bounds :
    (∀ u v : SixCity, sixCut u = true → sixCut v = true → sixCost u v ≤ 2) ∧
    (∀ u v : SixCity, sixCut u = false → sixCut v = true → 4 ≤ sixCost u v) ∧
    (2 : ℝ) + 2 * 1 = 4 := by
  refine ⟨fun u v hu hv => familyCost_inside_le (by norm_num) hu hv, ?_, by norm_num⟩
  intro u v hu hv
  have h := familyCost_cross_ge (k := 2) (h := 2) (e := 1) (by norm_num) hu hv
  simpa only [sixCost] using (by linarith only [h] : (4 : ℝ) ≤ familyCost 2 1 u v)

theorem sixPotential_values :
    (∀ u : SixCity, sixCut u = false → sixPotential u = 3) ∧
    (∀ u : SixCity, sixCut u = true → sixPotential u = 1) := by
  constructor
  · intro u hu
    cases u with
    | inl _ => simp only [sixPotential, familyPotential]; norm_num
    | inr _ => simp [sixCut, familyCut] at hu
  · intro u hu
    cases u with
    | inl _ => simp [sixCut, familyCut] at hu
    | inr _ => simp only [sixPotential, familyPotential]; norm_num

theorem sixPotential_valid (u v : SixCity) (huv : u ≠ v) :
    sixPotential u + sixPotential v ≤ sixCost u v :=
  familyPotential_valid (by norm_num) u v huv

theorem sixTour_tight :
    ∀ arc ∈ arcs b1 sixTour b1,
      sixCost arc.1 arc.2 = sixPotential arc.1 + sixPotential arc.2 := by
  rw [sixTour_eq_familyTour]
  exact familyTour_tight 1 2 1

theorem sixCost_lower_bound (r : SixCity) (l : List SixCity) (hl : IsTour r l) :
    (20 : ℝ) ≤ pathCost sixCost r l r := by
  have h := familyCost_lower_bound 1 (h := 2) (e := 1) (by norm_num) r l hl
  simpa only [sixCost] using (by norm_num at h; exact h)

/-- The tour `b1, a, b2, b3, a', b4` is optimal on `SixCity` and crosses the cut four times. -/
theorem sixTour_optimal :
    IsTour b1 sixTour ∧
    crossing sixCut b1 sixTour b1 = 4 ∧
    pathCost sixCost b1 sixTour b1 = 20 ∧
    ∀ l : List SixCity, IsTour b1 l →
      pathCost sixCost b1 sixTour b1 ≤ pathCost sixCost b1 l b1 := by
  rw [sixTour_eq_familyTour]
  obtain ⟨ht, hcross, hcost, hopt⟩ := familyTour_optimal 1 (h := 2) (e := 1) (by norm_num)
  refine ⟨ht, hcross, ?_, hopt⟩
  norm_num at hcost
  exact hcost

/-- Complete tour-level witness on six cities at `h = 2`, `e = 1`, and `H = 4`. -/
theorem sixCity_tour_sharpness :
    Fintype.card SixCity = 6 ∧
    (∀ u, sixCost u u = 0) ∧
    (∀ u v, sixCost u v = sixCost v u) ∧
    (∀ x y z, sixCost x z ≤ sixCost x y + sixCost y z) ∧
    (∀ x y z, sixCost x z ≤ max (sixCost x y) (sixCost y z) + 1) ∧
    (∀ u v, sixCut u = true → sixCut v = true → sixCost u v ≤ 2) ∧
    (∀ u v, sixCut u = false → sixCut v = true → 4 ≤ sixCost u v) ∧
    (∀ arc ∈ arcs b1 sixTour b1,
      sixCost arc.1 arc.2 = sixPotential arc.1 + sixPotential arc.2) ∧
    IsTour b1 sixTour ∧
    crossing sixCut b1 sixTour b1 = 4 ∧
    ∀ l : List SixCity, IsTour b1 l →
      pathCost sixCost b1 sixTour b1 ≤ pathCost sixCost b1 l b1 := by
  obtain ⟨ht, hcross, _, hopt⟩ := sixTour_optimal
  obtain ⟨hin, hcross_lo, _⟩ := sixCost_cut_bounds
  exact ⟨sixCity_card, sixCost_diag, sixCost_symm, sixCost_triangle,
    sixCost_approx_ultrametric, hin, hcross_lo, sixTour_tight, ht, hcross, hopt⟩

end SixCities

#print axioms tour_potential_lower_bound
#print axioms tour_optimal_of_tight_potential
#print axioms familyCost_triangle
#print axioms familyCost_approx_ultrametric
#print axioms familyCost_lower_bound
#print axioms familyTour_optimal
#print axioms sixCost_triangle
#print axioms sixCost_approx_ultrametric
#print axioms sixCost_lower_bound
#print axioms sixTour_optimal
#print axioms sixCity_tour_sharpness

end HyperbolicSharp
