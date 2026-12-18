import PathExclusion
import TourPermutation

/-!
# Global propagation of path exclusions

A tour rotation moves each directed edge to the root without a cost change.
Thus, a head-edge certificate applies to optimal tours with an arbitrary root.
-/

namespace PathPropagation

open PathExclusion

/-- Rotation at an internal vertex preserves optimality. -/
theorem optimal_rotate {V : Type*} {cost : V → V → ℝ} {r a : V} {p q : List V}
    (h : Optimal cost r (p ++ a :: q)) :
    Optimal cost a (q ++ r :: p) := by
  have hra : r ≠ a := by
    intro hra
    subst a
    exact h.1.2.1 (by simp)
  refine ⟨SelectedCutTours.rotate_isTour r a p q h.1, ?_⟩
  intro other hother
  have hrMem : r ∈ other := (hother.2.2 r).resolve_left hra
  obtain ⟨p', q', heq⟩ := List.mem_iff_append.mp hrMem
  subst other
  have hrotated := SelectedCutTours.rotate_isTour a r p' q' hother
  have hle := h.2 (q' ++ a :: p') hrotated
  calc
    TSPRealTours.pathCost cost a (q ++ r :: p) a =
        TSPRealTours.pathCost cost r (p ++ a :: q) r :=
      (SelectedCutTours.rotate_cost cost r a p q).symm
    _ ≤ TSPRealTours.pathCost cost r (q' ++ a :: p') r := hle
    _ = TSPRealTours.pathCost cost a (p' ++ r :: q') a :=
      (SelectedCutTours.rotate_cost cost a r p' q').symm

/-- An arc has a first, internal, last, or empty-list position. -/
theorem mem_arcs_cases {V : Type*} {s z a b : V} {tour : List V}
    (hmem : (a, b) ∈ SelectedCutTours.arcs s tour z) :
    (tour = [] ∧ a = s ∧ b = z) ∨
    (∃ q, tour = b :: q ∧ a = s) ∨
    (∃ p q, tour = p ++ a :: b :: q) ∨
    (∃ p, tour = p ++ [a] ∧ b = z) := by
  induction tour generalizing s with
  | nil =>
      simp [SelectedCutTours.arcs] at hmem
      exact Or.inl ⟨rfl, hmem.1, hmem.2⟩
  | cons x xs ih =>
      rw [SelectedCutTours.arcs_cons] at hmem
      rcases List.mem_cons.mp hmem with hhead | htail
      · simp only [Prod.mk.injEq] at hhead
        exact Or.inr (Or.inl ⟨xs, by simp [hhead.2], hhead.1⟩)
      · rcases ih (s := x) htail with hempty | hfirst | hinternal | hlast
        · rcases hempty with ⟨rfl, hax, hbz⟩
          exact Or.inr (Or.inr (Or.inr ⟨[], by simp [hax], hbz⟩))
        · rcases hfirst with ⟨q, hq, hax⟩
          exact Or.inr (Or.inr (Or.inl ⟨[], q, by simp [hq, hax]⟩))
        · rcases hinternal with ⟨p, q, rfl⟩
          exact Or.inr (Or.inr (Or.inl ⟨x :: p, q, by simp⟩))
        · rcases hlast with ⟨p, hp, hbz⟩
          exact Or.inr (Or.inr (Or.inr ⟨x :: p, by simp [hp], hbz⟩))

/-- Each non-loop tour arc can become the head edge of an optimal tour after rotation. -/
theorem exists_optimal_head_of_mem_arcs {V : Type*} {cost : V → V → ℝ}
    {r a b : V} {tour : List V} (h : Optimal cost r tour)
    (hab : a ≠ b) (hmem : (a, b) ∈ SelectedCutTours.arcs r tour r) :
    ∃ path, Optimal cost a (b :: path) := by
  rcases mem_arcs_cases hmem with hempty | hfirst | hinternal | hlast
  · rcases hempty with ⟨rfl, rfl, rfl⟩
    exact False.elim (hab rfl)
  · rcases hfirst with ⟨q, rfl, rfl⟩
    exact ⟨q, h⟩
  · rcases hinternal with ⟨p, q, rfl⟩
    have hr := optimal_rotate (p := p) (q := b :: q) h
    exact ⟨q ++ r :: p, by simpa [List.append_assoc] using hr⟩
  · rcases hlast with ⟨p, rfl, rfl⟩
    have hr := optimal_rotate (p := p) (q := []) h
    exact ⟨p, by simpa using hr⟩

/-- Avoidance on all arcs gives avoidance on all internal path edges. -/
theorem chain_of_arcs_avoid {V : Type*} {ruledOut : V → V → Prop}
    {start finish : V} {path : List V}
    (havoid : ∀ e ∈ SelectedCutTours.arcs start path finish, ¬ruledOut e.1 e.2) :
    path.Chain' fun x y => ¬ruledOut x y := by
  induction path generalizing start with
  | nil => simp
  | cons x path ih =>
      cases path with
      | nil => simp
      | cons y rest =>
          simp only [List.chain'_cons]
          constructor
          · apply havoid (x, y)
            rw [SelectedCutTours.arcs_cons, SelectedCutTours.arcs_cons]
            simp
          · apply ih
            intro e he
            apply havoid e
            rw [SelectedCutTours.arcs_cons]
            exact List.mem_cons_of_mem _ he

/-- All optimal tours do not use a relation in each directed arc. -/
def AllOptimalAvoid {V : Type*} (cost : V → V → ℝ) (ruledOut : V → V → Prop) : Prop :=
  ∀ r tour, Optimal cost r tour →
    ∀ e ∈ SelectedCutTours.arcs r tour r, ¬ruledOut e.1 e.2

/-- A head certificate propagates to tours with all roots. -/
theorem propagate_directed {V : Type*} {cost : V → V → ℝ}
    {ruledOut : V → V → Prop} (havoid : AllOptimalAvoid cost ruledOut)
    {a b : V} (hab : a ≠ b)
    (hexclude : ∀ path, Optimal cost a (b :: path) →
      (path.Chain' fun x y => ¬ruledOut x y) → False) :
    ∀ r tour, Optimal cost r tour →
      (a, b) ∉ SelectedCutTours.arcs r tour r := by
  intro r tour hoptimal hmem
  obtain ⟨path, hhead⟩ := exists_optimal_head_of_mem_arcs hoptimal hab hmem
  apply hexclude path hhead
  apply chain_of_arcs_avoid
  intro e he
  apply havoid a (b :: path) hhead e
  rw [SelectedCutTours.arcs_cons]
  exact List.mem_cons_of_mem _ he

/-- Two directed head certificates show that no tour uses the endpoint pair in the two directions. -/
theorem propagate_pair {V : Type*} {cost : V → V → ℝ}
    {ruledOut : V → V → Prop} (havoid : AllOptimalAvoid cost ruledOut)
    {a b : V} (hab : a ≠ b)
    (habExclude : ∀ path, Optimal cost a (b :: path) →
      (path.Chain' fun x y => ¬ruledOut x y) → False)
    (hbaExclude : ∀ path, Optimal cost b (a :: path) →
      (path.Chain' fun x y => ¬ruledOut x y) → False) :
    ∀ r tour, Optimal cost r tour →
      (a, b) ∉ SelectedCutTours.arcs r tour r ∧
      (b, a) ∉ SelectedCutTours.arcs r tour r := by
  intro r tour hoptimal
  exact ⟨propagate_directed havoid hab habExclude r tour hoptimal,
    propagate_directed havoid hab.symm hbaExclude r tour hoptimal⟩

#print axioms optimal_rotate
#print axioms exists_optimal_head_of_mem_arcs
#print axioms propagate_directed
#print axioms propagate_pair

end PathPropagation

