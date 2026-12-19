import GraphBoundary
import HexagonTable
import RetainedSquares

/-!
# Feasibility of the hexagon point

A 3-edge-connected cubic graph gives a subtour feasible point for each light
weight from `1 / 3` to `1 / 2`. At `1 / 2`, the squares contain all fractional
edges.
-/

namespace Hexagon

open Finset FundamentalMatch FractionalCuts RailBridge

section Matchings

variable {V E : Type}

private lemma step_matching : IsMatching (step (V := V)) := by
  constructor
  · rintro ⟨u, i, b⟩
    cases b <;> simp [step]
  · rintro ⟨u, i, b⟩ h
    cases b <;> simp [step] at h

private lemma heavy_matching : IsMatching (heavy (V := V)) := by
  constructor
  · rintro ⟨u, i, b⟩
    simp [heavy]
  · rintro ⟨u, i, b⟩ h
    cases b <;> simp [heavy] at h

private lemma step_internal : Internal (Prod.fst : City V → V) step := by
  rintro ⟨u, i, b⟩
  cases b <;> rfl

private lemma heavy_internal : Internal (Prod.fst : City V → V) heavy := by
  rintro ⟨u, i, b⟩
  rfl

private lemma light_external (w : Wiring V E) (p : City V) :
    (w.light p).1 ≠ p.1 := by
  obtain ⟨⟨e, s, b⟩, rfl⟩ := w.square.surjective p
  change (w.light (w.tip e s b)).1 ≠ (w.tip e s b).1
  rw [w.light_tip]
  cases s
  · exact (w.distinct e).symm
  · exact w.distinct e

private lemma light_matching (w : Wiring V E) : IsMatching w.light := by
  constructor
  · intro p
    obtain ⟨⟨e, s, b⟩, rfl⟩ := w.square.surjective p
    change w.light (w.light (w.tip e s b)) = w.tip e s b
    rw [w.light_tip, w.light_tip, Bool.not_not]
  · intro p hp
    exact light_external w p (congrArg Prod.fst hp)

private lemma step_ne_heavy (p : City V) : step p ≠ heavy p := by
  rcases p with ⟨u, i, b⟩
  intro h
  have hi : (step (u, i, b)).2.1 = (heavy (u, i, b)).2.1 :=
    congrArg (fun q : City V => q.2.1) h
  cases b <;> fin_cases i <;> simp [step, heavy] at hi

private lemma step_ne_light (w : Wiring V E) (p : City V) : step p ≠ w.light p := by
  intro h
  exact light_external w p ((congrArg Prod.fst h).symm.trans (step_internal p))

private lemma heavy_ne_light (w : Wiring V E) (p : City V) : heavy p ≠ w.light p := by
  intro h
  exact light_external w p ((congrArg Prod.fst h).symm.trans (heavy_internal p))

private lemma heavy_comm_light (w : Wiring V E) : Function.Commute heavy w.light := by
  intro p
  obtain ⟨⟨e, s, b⟩, rfl⟩ := w.square.surjective p
  change heavy (w.light (w.tip e s b)) = w.light (heavy (w.tip e s b))
  rw [w.light_tip, w.heavy_tip, w.heavy_tip, w.light_tip]

private lemma fiber_connected :
    FiberConnected (Prod.fst : City V → V) step heavy := by
  intro c hstep hheavy p q hpq
  rcases p with ⟨u, i, b⟩
  rcases q with ⟨v, j, d⟩
  dsimp only at hpq
  subst hpq
  have h0 : c (u, 0, true) = c (u, 0, false) := hheavy (u, 0, false)
  have h1 : c (u, 1, false) = c (u, 0, true) := hstep (u, 0, true)
  have h2 : c (u, 1, true) = c (u, 1, false) := hheavy (u, 1, false)
  have h3 : c (u, 2, false) = c (u, 1, true) := hstep (u, 1, true)
  have h4 : c (u, 2, true) = c (u, 2, false) := hheavy (u, 2, false)
  have hall : ∀ (k : Slot) (x : Bool), c (u, k, x) = c (u, 0, false) := by
    intro k x
    fin_cases k <;> cases x
    · rfl
    · exact h0
    · exact h1.trans h0
    · exact h2.trans (h1.trans h0)
    · exact h3.trans (h2.trans (h1.trans h0))
    · exact h4.trans (h3.trans (h2.trans (h1.trans h0)))
  exact (hall i b).trans (hall j d).symm

end Matchings

section Main

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- A 3-edge-connected wiring gives a subtour feasible point for each light
weight from `1 / 3` to `1 / 2`. -/
theorem Wiring.variable_feasible (w : Wiring V E)
    (hc : ∀ f : V → Bool, PathSubtour.Nonconstant f → 3 ≤ boundary w.ends f)
    (a : E → ℝ) (ha : ∀ e, 1/3 ≤ a e) (hu : ∀ e, a e ≤ 1/2) :
    SubtourFeasible (squareTable w.square step heavy w.light a) := by
  have hsurj : Function.Surjective (Prod.fst : City V → V) :=
    fun u => ⟨(u, 0, false), rfl⟩
  rw [square_subtour_iff hsurj step_matching heavy_matching (light_matching w)
    step_internal heavy_internal (light_external w) fiber_connected
    (heavy_comm_light w) w.heavy_tip w.light_tip a
    (fun e => by linarith [ha e]) hu]
  intro g hne
  have hcut : (3 : ℝ) ≤ (boundary w.ends g : ℝ) := by exact_mod_cast hc g hne
  apply le_trans (b := (boundary w.ends g : ℝ) * (2/3)) (by linarith)
  rw [boundary, Nat.cast_sum, sum_mul]
  refine sum_le_sum fun e _ => ?_
  change (jump (g (w.ends e).1) (g (w.ends e).2) : ℝ) * (2/3) ≤
    if g (w.ends e).1 ≠ g (w.ends e).2 then 2 * a e else 0
  by_cases h : g (w.ends e).1 = g (w.ends e).2
  · simp [jump,h]
  simp [jump,h]
  linarith [ha e]

theorem Wiring.feasible (w : Wiring V E)
    (hc : ∀ f : V → Bool, PathSubtour.Nonconstant f → 3 ≤ boundary w.ends f)
    (a : ℝ) (ha : 1/3 ≤ a) (hu : a ≤ 1/2) : SubtourFeasible (w.point a) := by
  exact w.variable_feasible hc (fun _ => a) (fun _ => ha) (fun _ => hu)

/-- At light weight `1 / 2`, the wiring squares contain all fractional edges. -/
theorem Wiring.half [DecidableEq E] (w : Wiring V E)
    (hc : ∀ f : V → Bool, PathSubtour.Nonconstant f → 3 ≤ boundary w.ends f) :
    SquareAxes.Point (fun x => w.square x) (w.point (1/2)) := by
  refine
    { feasible := w.feasible hc (1 / 2) (by norm_num) (by norm_num)
      injective := w.square.injective
      half := ?_
      support := ?_ }
  · rintro e ⟨b, d⟩
    cases b <;> cases d
    · rw [show w.square (e, SquareAxes.next (false, false)) =
          heavy (w.square (e, false, false)) from (w.heavy_tip e false false).symm,
        Wiring.point, table_H _ step_ne_heavy (heavy_ne_light w)]
      norm_num
    · rw [show w.square (e, SquareAxes.next (false, true)) =
          w.light (w.square (e, false, true)) from (w.light_tip e false true).symm,
        Wiring.point, table_L _ (step_ne_light w) (heavy_ne_light w)]
    · rw [show w.square (e, SquareAxes.next (true, false)) =
          w.light (w.square (e, true, false)) from (w.light_tip e true false).symm,
        Wiring.point, table_L _ (step_ne_light w) (heavy_ne_light w)]
    · rw [show w.square (e, SquareAxes.next (true, true)) =
          heavy (w.square (e, true, true)) from (w.heavy_tip e true true).symm,
        Wiring.point, table_H _ step_ne_heavy (heavy_ne_light w)]
      norm_num
  · intro x y hpos hlt
    obtain ⟨⟨e, b, d⟩, rfl⟩ := w.square.surjective x
    by_cases hM : y = step (w.square (e, b, d))
    · rw [hM, Wiring.point, table_M _ step_ne_heavy (step_ne_light w)] at hlt
      exact absurd hlt (lt_irrefl 1)
    by_cases hH : y = heavy (w.square (e, b, d))
    · subst hH
      rw [show heavy (w.square (e, b, d)) = w.square (e, b, !d) from w.heavy_tip e b d]
      cases b <;> cases d
      · exact ⟨e, (false, false), Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨e, (false, false), Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨e, (true, true), Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨e, (true, true), Or.inl ⟨rfl, rfl⟩⟩
    by_cases hL : y = w.light (w.square (e, b, d))
    · subst hL
      rw [show w.light (w.square (e, b, d)) = w.square (e, !b, d) from w.light_tip e b d]
      cases b <;> cases d
      · exact ⟨e, (true, false), Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨e, (false, true), Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨e, (true, false), Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨e, (false, true), Or.inr ⟨rfl, rfl⟩⟩
    · rw [Wiring.point, table_other _ hM hH hL] at hpos
      exact absurd hpos (lt_irrefl 0)

#print axioms Wiring.feasible
#print axioms Wiring.half

end Main

end Hexagon
