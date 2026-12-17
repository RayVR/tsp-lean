import RankObstruction

/-!
# Directed Tour Projection

A positive clone penalty preserves the triangle inequality. A projected tour gives a lower
bound for each tour on the clone set.
-/

namespace DirectedProjection

open TSPRealTours SelectedCutTours

variable {V W : Type*}

/-- Add a unit cost between different clones and scale the projected cost. -/
def cost [DecidableEq W] (p : W → V) (c : V → V → ℝ) (M : ℝ) (u v : W) : ℝ :=
  M * c (p u) (p v) + if u = v then 0 else 1

theorem cost_self [DecidableEq W] (p : W → V) (c : V → V → ℝ) (M : ℝ)
    (hdiag : ∀ u, c u u = 0) (u : W) : cost p c M u u = 0 := by
  simp [cost, hdiag]

private theorem cost_nonneg (c : V → V → ℝ) (hdiag : ∀ u, c u u = 0)
    (hpos : ∀ u v, u ≠ v → 1 ≤ c u v) (u v : V) : 0 ≤ c u v := by
  by_cases h : u = v
  · subst v
    simp [hdiag]
  · exact (zero_le_one.trans (hpos u v h))

theorem one_le_cost [DecidableEq W] (p : W → V) (c : V → V → ℝ) {M : ℝ} (hM : 0 < M)
    (hdiag : ∀ u, c u u = 0) (hpos : ∀ u v, u ≠ v → 1 ≤ c u v)
    {u v : W} (huv : u ≠ v) : 1 ≤ cost p c M u v := by
  unfold cost
  rw [if_neg huv]
  exact le_add_of_nonneg_left (mul_nonneg hM.le (cost_nonneg c hdiag hpos _ _))

private theorem cost_nonnegative [DecidableEq W] (p : W → V) (c : V → V → ℝ)
    {M : ℝ} (hM : 0 < M) (hdiag : ∀ u, c u u = 0)
    (hpos : ∀ u v, u ≠ v → 1 ≤ c u v) (u v : W) : 0 ≤ cost p c M u v := by
  unfold cost
  exact add_nonneg (mul_nonneg hM.le (cost_nonneg c hdiag hpos _ _)) (by split_ifs <;> norm_num)

theorem cost_triangle [DecidableEq W] (p : W → V) (c : V → V → ℝ) {M : ℝ} (hM : 0 < M)
    (hdiag : ∀ u, c u u = 0) (hpos : ∀ u v, u ≠ v → 1 ≤ c u v)
    (htriangle : ∀ u v w, c u w ≤ c u v + c v w)
    (u v w : W) : cost p c M u w ≤ cost p c M u v + cost p c M v w := by
  by_cases huw : u = w
  · subst w
    rw [cost_self p c M hdiag]
    exact add_nonneg (cost_nonnegative p c hM hdiag hpos u v)
      (cost_nonnegative p c hM hdiag hpos v u)
  by_cases huv : u = v
  · subst v
    rw [cost_self p c M hdiag, zero_add]
  by_cases hvw : v = w
  · subst w
    rw [cost_self p c M hdiag, add_zero]
  unfold cost
  rw [if_neg huw, if_neg huv, if_neg hvw]
  have hscaled := mul_le_mul_of_nonneg_left (htriangle (p u) (p v) (p w)) hM.le
  linarith

private lemma pathCost_insert_le (c : V → V → ℝ)
    (htriangle : ∀ x y z, c x z ≤ c x y + c y z)
    (x y z : V) (l : List V) :
    pathCost c x l z ≤ c x y + pathCost c y l z := by
  cases l with
  | nil => exact htriangle x y z
  | cons w l =>
      simp only [pathCost]
      linarith [htriangle x y w]

private lemma pathCost_le_of_sublist (c : V → V → ℝ)
    (htriangle : ∀ x y z, c x z ≤ c x y + c y z)
    {l₁ l₂ : List V} (hsub : l₁.Sublist l₂) (x z : V) :
    pathCost c x l₁ z ≤ pathCost c x l₂ z := by
  induction hsub generalizing x with
  | slnil => rfl
  | cons y hsub ih =>
      exact (pathCost_insert_le c htriangle x y z _).trans
        (add_le_add_left (ih y) _)
  | cons₂ y hsub ih =>
      simp only [pathCost]
      exact add_le_add_left (ih y) _

private def projectedTour [DecidableEq V] (p : W → V) (a : W) (z : List W) : List V :=
  ((z.map p).filter fun v => v ≠ p a).dedup

private theorem projectedTour_isTour [DecidableEq V] (p : W → V) (hp : Function.Surjective p)
    {a : W} {z : List W} (htour : IsTour a z) : IsTour (p a) (projectedTour p a z) := by
  refine ⟨List.nodup_dedup _, by simp [projectedTour], fun v => ?_⟩
  obtain ⟨u,rfl⟩ := hp v
  by_cases hpa : p u = p a
  · exact Or.inl hpa
  · have hua : u ≠ a := fun h => hpa (congrArg p h)
    apply Or.inr
    apply List.mem_dedup.mpr
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨u, (htour.2.2 u).resolve_left hua, rfl⟩, ?_⟩
    simpa using hpa

private theorem pathCost_map (p : W → V) (c : V → V → ℝ)
    (a : W) (z : List W) (w : W) :
    pathCost c (p a) (z.map p) (p w) =
      pathCost (fun u v => c (p u) (p v)) a z w := by
  induction z generalizing a with
  | nil => rfl
  | cons u z ih =>
      simp only [List.map_cons, pathCost, ih]

private theorem projected_lower [DecidableEq V] (p : W → V) (hp : Function.Surjective p)
    (c : V → V → ℝ) (htriangle : ∀ u v w, c u w ≤ c u v + c v w)
    (C : ℝ) (hlower : ∀ r l, IsTour r l → C ≤ pathCost c r l r)
    {a : W} {z : List W} (htour : IsTour a z) :
    C ≤ pathCost (fun u v => c (p u) (p v)) a z a := by
  have hsub : projectedTour p a z |>.Sublist (z.map p) :=
    (List.dedup_sublist _).trans List.filter_sublist
  calc
    C ≤ pathCost c (p a) (projectedTour p a z) (p a) :=
      hlower _ _ (projectedTour_isTour p hp htour)
    _ ≤ pathCost c (p a) (z.map p) (p a) :=
      pathCost_le_of_sublist c htriangle hsub _ _
    _ = _ := pathCost_map p c a z a

/-- A shortcut of a projected tour is a tour with no more cost. -/
theorem exists_shortcut_tour [DecidableEq V] (p : W → V) (hp : Function.Surjective p)
    (c : V → V → ℝ) (htriangle : ∀ u v w, c u w ≤ c u v + c v w)
    {a : W} {z : List W} (htour : IsTour a z) :
    ∃ l : List V, IsTour (p a) l ∧
      pathCost c (p a) l (p a) ≤
        pathCost (fun u v ↦ c (p u) (p v)) a z a := by
  let l := projectedTour p a z
  refine ⟨l, projectedTour_isTour p hp htour, ?_⟩
  have hsub : l.Sublist (z.map p) :=
    (List.dedup_sublist _).trans List.filter_sublist
  calc
    pathCost c (p a) l (p a) ≤ pathCost c (p a) (z.map p) (p a) :=
      pathCost_le_of_sublist c htriangle hsub _ _
    _ = _ := pathCost_map p c a z a

private theorem sum_scaled_add_one (M : ℝ) (f : W × W → ℝ) (l : List (W × W)) :
    (l.map (fun e => M * f e + 1)).sum = M * (l.map f).sum + l.length := by
  induction l with
  | nil => simp
  | cons e l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
      ring

private theorem cost_formula [Fintype W] [DecidableEq W] [Nontrivial W]
    (p : W → V) (c : V → V → ℝ) (M : ℝ)
    {a : W} {z : List W} (htour : IsTour a z) :
    pathCost (cost p c M) a z a =
      M * pathCost (fun u v => c (p u) (p v)) a z a + Fintype.card W := by
  have hcard : 2 ≤ Fintype.card W := Fintype.one_lt_card
  rw [RankObstruction.pathCost_eq_sum_arcs, RankObstruction.pathCost_eq_sum_arcs]
  have hmap :
      ((arcs a z a).map (fun e => cost p c M e.1 e.2)).sum =
        ((arcs a z a).map (fun e => M * c (p e.1) (p e.2) + 1)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro e he
    unfold cost
    rw [if_neg (RankObstruction.arc_ne_of_tour htour hcard he)]
  rw [hmap, sum_scaled_add_one]
  rw [RankObstruction.arcs_length, RankObstruction.tour_length_eq_card htour]

/-- Each clone tour costs the scaled projected lower bound plus one unit for each clone. -/
theorem tour_lower [Fintype W] [DecidableEq V] [DecidableEq W] [Nontrivial W]
    (p : W → V) (hp : Function.Surjective p)
    (c : V → V → ℝ) (htriangle : ∀ u v w, c u w ≤ c u v + c v w)
    (M C : ℝ) (hM : 0 < M)
    (hlower : ∀ r l, IsTour r l → C ≤ pathCost c r l r)
    {a : W} {z : List W} (htour : IsTour a z) :
    M*C + Fintype.card W ≤ pathCost (cost p c M) a z a := by
  rw [cost_formula p c M htour]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (projected_lower p hp c htriangle C hlower htour) hM.le) _

#print axioms cost_self
#print axioms one_le_cost
#print axioms cost_triangle
#print axioms tour_lower
#print axioms exists_shortcut_tour

end DirectedProjection
