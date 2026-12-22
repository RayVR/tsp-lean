import VertexDirection
import IntegralColumns
import ExtremeDirection

/-!
# Denominators of extreme subtour points

Each extreme subtour point has one positive integer denominator.
-/

namespace FractionalCuts

open Finset Matrix Set

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A feasible midpoint at an extreme point has equal endpoints. -/
theorem extreme_midpoint_unique {x : V → V → ℝ}
    (hx : x ∈ extremePoints ℝ {y : V → V → ℝ | SubtourFeasible y}) :
    ∀ a b : V → V → ℝ, SubtourFeasible a → SubtourFeasible b →
      (∀ u v, a u v + b u v = 2 * x u v) → a = b := by
  intro a b ha hb hab
  by_cases heq : a = b
  · exact heq
  have hseg : x ∈ openSegment ℝ a b := by
    rw [mem_openSegment_iff_div]
    refine ⟨1, 1, one_pos, one_pos, ?_⟩
    funext u v
    have huv := hab u v
    change (1 / (1 + 1) : ℝ) * a u v + (1 / (1 + 1) : ℝ) * b u v = x u v
    linarith
  exact (hx.2 ha hb hseg).1.trans (hx.2 ha hb hseg).2.symm

private abbrev Coord (V : Type) := V × V

private abbrev ZeroCoord (x : V → V → ℝ) :=
  {e : Coord V // x e.1 e.2 = 0}

private abbrev TightSet (x : V → V → ℝ) :=
  {S : Finset V // IsTightCut x S}

private abbrev Row (x : V → V → ℝ) :=
  (Coord V ⊕ V) ⊕ (ZeroCoord x ⊕ TightSet x)

private def delta (s t : Coord V) : ℤ := if t = s then 1 else 0

private def equations (x : V → V → ℝ) : Matrix (Row x) (Coord V) ℤ
  | .inl (.inl s), t => delta s t - delta (s.2, s.1) t
  | .inl (.inr i), t => if t.1 = i then 1 else 0
  | .inr (.inl e), t => delta e.1 t
  | .inr (.inr S), t => if t.1 ∈ S.1 ∧ t.2 ∉ S.1 then 1 else 0

private def rightSide (x : V → V → ℝ) : Row x → ℤ
  | .inl (.inl _) => 0
  | .inl (.inr _) => 2
  | .inr (.inl _) => 0
  | .inr (.inr _) => 2

private def castReal {A B : Type} (M : Matrix A B ℤ) : Matrix A B ℝ :=
  fun i j => M i j

private theorem sum_delta (s : Coord V) (z : Coord V → ℝ) :
    ∑ t, (delta s t : ℝ) * z t = z s := by
  classical
  simp [delta]

private theorem sum_row (i : V) (z : Coord V → ℝ) :
    ∑ t, (if t.1 = i then (1 : ℝ) else 0) * z t = ∑ j, z (i, j) := by
  rw [Fintype.sum_prod_type]
  simp

private theorem sum_cut (S : Finset V) (z : Coord V → ℝ) :
    ∑ t, (if t.1 ∈ S ∧ t.2 ∉ S then (1 : ℝ) else 0) * z t =
      cutWeight (fun i j => z (i, j)) S := by
  rw [Fintype.sum_prod_type]
  unfold cutWeight crossWeight
  calc
    _ = ∑ i, if i ∈ S then ∑ j, if j ∉ S then z (i, j) else 0 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ S <;> simp [hi]
    _ = _ := by
      simp only [← Finset.sum_filter, Finset.filter_univ_mem]
      have hcomp : (Finset.univ.filter fun a : V => a ∉ S) = Sᶜ := by
        ext a
        simp
      rw [hcomp]

private theorem equations_bound (x : V → V → ℝ) :
    ∀ r t, |equations x r t| ≤ 1 := by
  intro r t
  rcases r with (s | i) | (e | S)
  all_goals simp only [equations]
  · unfold delta
    split_ifs <;> norm_num
  · split_ifs <;> norm_num
  · unfold delta
    split_ifs <;> norm_num
  · split_ifs <;> norm_num

private theorem point_solves {x : V → V → ℝ} (hx : SubtourFeasible x) :
    castReal (equations x) *ᵥ (fun t => x t.1 t.2) =
      fun r : Row x => (rightSide x r : ℝ) := by
  funext r
  rcases r with (s | i) | (e | S)
  · simp only [castReal, equations, rightSide, Matrix.mulVec, dotProduct,
      Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
    rw [sum_delta, sum_delta, hx.symm]
    simp
  · simp only [castReal, equations, rightSide, Matrix.mulVec, dotProduct]
    push_cast
    rw [sum_row]
    exact hx.row_sum i
  · simp only [castReal, equations, rightSide, Matrix.mulVec, dotProduct]
    rw [sum_delta, e.2]
    simp
  · simp only [castReal, equations, rightSide, Matrix.mulVec, dotProduct]
    push_cast
    rw [sum_cut]
    exact S.2.2.2

private theorem kernel_zero {x : V → V → ℝ}
    (hx : x ∈ extremePoints ℝ {y : V → V → ℝ | SubtourFeasible y})
    {z : Coord V → ℝ} (hz : castReal (equations x) *ᵥ z = 0) : z = 0 := by
  have hr (r : Row x) : (castReal (equations x) *ᵥ z) r = 0 := by
    rw [hz]
    rfl
  have hsymm : ∀ i j, z (i, j) = z (j, i) := by
    intro i j
    have h := hr (.inl (.inl (i, j)))
    simp only [castReal, equations, Matrix.mulVec, dotProduct, Int.cast_sub,
      sub_mul, Finset.sum_sub_distrib] at h
    rw [sum_delta, sum_delta] at h
    linarith
  have hsupp : ∀ i j, x i j = 0 → z (i, j) = 0 := by
    intro i j hzero
    have h := hr (.inr (.inl ⟨(i, j), hzero⟩))
    simp only [castReal, equations, Matrix.mulVec, dotProduct] at h
    rwa [sum_delta] at h
  have htight : ∀ S, IsTightCut x S →
      cutWeight (fun i j => z (i, j)) S = 0 := by
    intro S hS
    have h := hr (.inr (.inr ⟨S, hS⟩))
    simp only [castReal, equations, Matrix.mulVec, dotProduct] at h
    push_cast at h
    rwa [sum_cut] at h
  have hzero := direction_zero hx.1 (extreme_midpoint_unique hx)
    (fun i j => z (i, j)) hsymm hsupp htight
  funext t
  exact congrFun (congrFun hzero t.1) t.2

/-- An extreme subtour point has one bounded positive integer denominator. -/
theorem extreme_subtour_denominator {x : V → V → ℝ}
    (hx : x ∈ extremePoints ℝ {y : V → V → ℝ | SubtourFeasible y}) :
    ∃ d : ℕ, 0 < d ∧ d ≤ (Fintype.card V ^ 2).factorial ∧
      ∀ a b, ∃ k : ℕ, (d : ℝ) * x a b = (k : ℝ) := by
  classical
  let D := equations x
  have hli : LinearIndependent ℝ (fun t => fun r => (D r t : ℝ)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro w hw t
    have h0 : castReal (equations x) *ᵥ w = 0 := by
      funext r
      simpa [castReal, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm, D] using
        congrFun hw r
    exact congrFun (kernel_zero hx h0) t
  obtain ⟨d, hd, hbound, _, hint⟩ := integral_scale_of_independent D (rightSide x)
    (fun t => x t.1 t.2) (fun t => hx.1.nonneg t.1 t.2) (point_solves hx.1) hli
    (equations_bound x)
  refine ⟨d, hd, ?_, fun a b => hint (a, b)⟩
  simpa [Coord, Fintype.card_prod, pow_two] using hbound

#print axioms extreme_subtour_denominator

end

end FractionalCuts
