import Localizing
import LiftedSubtour

/-!
The moment matrix has order `d + 1` and uses degrees through `2*d + 2`.
The subtour localizing matrices have order `d` and use degrees through `2*d + 1`.
The equality tests have monomial multipliers through degree `2*d`.
-/

namespace SubtourSquares

open LiteralLifting Localizing LiftedSubtour

section Definitions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Ordered pairs of vertices in different parts of `f`. -/
def cutEdges (f : V → Bool) : Finset (V × V) :=
  Finset.univ.filter (fun e : V × V => f e.1 ≠ f e.2)

/-- Linear subtour residual on `m` for the cut `f`. -/
noncomputable def subtourResidual (m : Finset (V × V) → ℝ) (f : V → Bool) : Finset (V × V) → ℝ :=
  linearResidual m (-2) (cutEdges f) (fun _ => (1 / 2 : ℝ))

/-- Sum-of-squares condition on square-free edge moments of half-degree `d + 1`. -/
structure SubtourSOS (d : ℕ) (m : Finset (V × V) → ℝ) : Prop where
  norm : m ∅ = 1
  psd : PSD (d + 1) m
  subtour_psd :
    ∀ f : V → Bool, (∃ a b : V, f a ≠ f b) →
      PSD d (subtourResidual m f)
  symm :
    ∀ U : Finset (V × V), U.card ≤ 2 * d →
      ∀ i j : V, m (insert (i, j) U) = m (insert (j, i) U)
  diag :
    ∀ U : Finset (V × V), U.card ≤ 2 * d →
      ∀ i : V, m (insert (i, i) U) = 0
  row_sum :
    ∀ U : Finset (V × V), U.card ≤ 2 * d →
      ∀ i : V, ∑ j : V, m (insert (i, j) U) = 2 * m U

/-- Square-free moment functional of a point `x`. -/
def pointMoments (x : V → V → ℝ) (U : Finset (V × V)) : ℝ :=
  ∏ e ∈ U, x e.1 e.2

end Definitions

section BoxBounds

variable {V : Type*} [DecidableEq V]

/-- The signed test `eval m S N` is nonnegative from `PSD (d + 1) m`. -/
theorem eval_nonneg_of_psd {d : ℕ} {m : Finset (V × V) → ℝ}
    (hpsd : PSD (d + 1) m)
    (S : Finset (V × V)) (N : List (V × V)) (hbudget : S.card + N.length ≤ d) :
    0 ≤ eval m S N :=
  psd_eval_nonneg hpsd S N (Nat.le_succ_of_le hbudget)

/-- The lower box bound `0 ≤ eval m (insert e S) N` comes from `PSD (d + 1) m`. -/
theorem eval_insert_nonneg_of_psd {d : ℕ} {m : Finset (V × V) → ℝ}
    (hpsd : PSD (d + 1) m) (e : V × V)
    (S : Finset (V × V)) (N : List (V × V)) (hbudget : S.card + N.length ≤ d) :
    0 ≤ eval m (insert e S) N := by
  refine psd_eval_nonneg hpsd (insert e S) N ?_
  have hcard := Finset.card_insert_le e S
  omega

/-- The upper box bound `eval m (insert e S) N ≤ eval m S N` comes from `PSD (d + 1) m`. -/
theorem eval_insert_le_of_psd {d : ℕ} {m : Finset (V × V) → ℝ}
    (hpsd : PSD (d + 1) m) (e : V × V)
    (S : Finset (V × V)) (N : List (V × V)) (hbudget : S.card + N.length ≤ d) :
    eval m (insert e S) N ≤ eval m S N := by
  have hneg : 0 ≤ eval m S (e :: N) := by
    refine psd_eval_nonneg hpsd S (e :: N) ?_
    simp only [List.length_cons]
    omega
  rw [eval] at hneg
  exact sub_nonneg.mp hneg

end BoxBounds

section Forward

variable {V : Type*} [Fintype V]

private theorem sum_cutEdges (f : V → Bool) (g : V → V → ℝ) :
    ∑ e ∈ cutEdges f, g e.1 e.2 =
      ∑ i : V, ∑ j ∈ Finset.univ.filter (fun j => f i ≠ f j), g i j := by
  unfold cutEdges
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_filter]

variable [DecidableEq V]

/-- Each signed test with `S.card + N.length ≤ d` satisfies `LiftedSubtour.feasible`. -/
theorem feasible_eval {d : ℕ} {m : Finset (V × V) → ℝ} (h : SubtourSOS d m)
    (S : Finset (V × V)) (N : List (V × V)) (hbudget : S.card + N.length ≤ d) :
    feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N) where
  nonneg_q := eval_nonneg_of_psd h.psd S N hbudget
  nonneg_x i j := eval_insert_nonneg_of_psd h.psd (i, j) S N hbudget
  le_q i j := eval_insert_le_of_psd h.psd (i, j) S N hbudget
  symm i j := by
    rw [← eval_insert, ← eval_insert]
    exact eval_congr fun U hU => h.symm U (by omega) i j
  diag i := by
    rw [← eval_insert, ← eval_zero S N]
    exact eval_congr fun U hU => h.diag U (by omega) i
  row_sum i := by
    calc ∑ j : V, eval m (insert (i, j) S) N
        = ∑ j : V, eval (fun U => m (insert (i, j) U)) S N :=
            Finset.sum_congr rfl fun j _ => (eval_insert m (i, j) S N).symm
      _ = eval (fun U => ∑ j : V, m (insert (i, j) U)) S N :=
            (eval_sum Finset.univ (fun j U => m (insert (i, j) U)) S N).symm
      _ = eval (fun U => 2 * m U) S N :=
            eval_congr fun U hU => h.row_sum U (by omega) i
      _ = 2 * eval m S N :=
            eval_const_mul 2 m S N
  subtour f hf := by
    have hres := psd_linearResidual_eval_nonneg (h.subtour_psd f hf) S N hbudget
    rw [← Finset.mul_sum] at hres
    have hcut :
        ∑ e ∈ cutEdges f, eval m (insert e S) N =
          ∑ i : V, ∑ j ∈ Finset.univ.filter (fun j => f i ≠ f j),
            eval m (insert (i, j) S) N := by
      simpa using sum_cutEdges f (fun i j => eval m (insert (i, j) S) N)
    rw [hcut, add_comm, neg_mul, ← sub_eq_add_neg] at hres
    exact sub_nonneg.mp hres

/-- `SubtourSOS d m` gives `m ∅ = 1` and `LiftedSubtour.feasible` on all signed tests with `S.card + N.length ≤ d`. -/
theorem norm_and_feasible_eval {d : ℕ} {m : Finset (V × V) → ℝ} (h : SubtourSOS d m) :
    m ∅ = 1 ∧
      ∀ (S : Finset (V × V)) (N : List (V × V)), S.card + N.length ≤ d →
        feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N) :=
  ⟨h.norm, fun S N hbudget => feasible_eval h S N hbudget⟩

end Forward

section Converse

variable {V : Type*} [DecidableEq V]

private theorem pointMoments_insert (x : V → V → ℝ)
    (hbin : ∀ i j : V, x i j = 0 ∨ x i j = 1)
    (e : V × V) (U : Finset (V × V)) :
    pointMoments x (insert e U) = x e.1 e.2 * pointMoments x U := by
  by_cases he : e ∈ U
  · rw [Finset.insert_eq_of_mem he]
    unfold pointMoments
    rw [← Finset.mul_prod_erase U (fun f => x f.1 f.2) he, ← mul_assoc]
    rcases hbin e.1 e.2 with h0 | h1
    · simp [h0]
    · simp [h1]
  · unfold pointMoments
    exact Finset.prod_insert he

private theorem pointMoments_union (x : V → V → ℝ)
    (hbin : ∀ i j : V, x i j = 0 ∨ x i j = 1)
    (A B : Finset (V × V)) :
    pointMoments x (A ∪ B) = pointMoments x A * pointMoments x B := by
  induction A using Finset.induction_on with
  | empty =>
    simp [pointMoments]
  | @insert e A he ih =>
    rw [Finset.insert_union, pointMoments_insert x hbin e (A ∪ B), ih,
      pointMoments_insert x hbin e A, mul_assoc]

private theorem psd_pointMoments (x : V → V → ℝ)
    (hbin : ∀ i j : V, x i j = 0 ∨ x i j = 1) (k : ℕ) :
    PSD k (pointMoments x) := by
  intro T _ S y _
  have hfac :
      (∑ i : T, ∑ j : T, y i * y j * pointMoments x (S i ∪ S j)) =
        (∑ i : T, y i * pointMoments x (S i)) * (∑ j : T, y j * pointMoments x (S j)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pointMoments_union x hbin (S i) (S j)]
    ring
  rw [hfac]
  exact mul_self_nonneg _

private theorem psd_const_mul {d : ℕ} {m : Finset (V × V) → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hpsd : PSD d m) :
    PSD d (fun U => c * m U) := by
  intro T _ S y hS
  have hfac :
      (∑ i : T, ∑ j : T, y i * y j * (c * m (S i ∪ S j))) =
        c * ∑ i : T, ∑ j : T, y i * y j * m (S i ∪ S j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hfac]
  exact mul_nonneg hc (hpsd T S y hS)

variable [Fintype V]

/-- Each zero-one feasible point gives `SubtourSOS d` moments for all orders. -/
theorem pointMoments_subtourSOS (x : V → V → ℝ)
    (hx : feasible 1 x)
    (hbin : ∀ i j : V, x i j = 0 ∨ x i j = 1) (d : ℕ) :
    SubtourSOS d (pointMoments x) where
  norm := by
    simp [pointMoments]
  psd := psd_pointMoments x hbin (d + 1)
  subtour_psd f hf := by
    let c : ℝ := (-2 : ℝ) + (1 / 2 : ℝ) * ∑ e ∈ cutEdges f, x e.1 e.2
    have hc : 0 ≤ c := by
      have hsub := hx.subtour f hf
      rw [mul_one, ← sum_cutEdges f x] at hsub
      have hsub' : 0 ≤ (1 / 2 : ℝ) * (∑ e ∈ cutEdges f, x e.1 e.2) - 2 := sub_nonneg.mpr hsub
      simpa [c, sub_eq_add_neg, add_comm] using hsub'
    have hEq : subtourResidual (pointMoments x) f = fun U => c * pointMoments x U := by
      funext U
      unfold subtourResidual linearResidual
      have hsum :
          ∑ e ∈ cutEdges f, (1 / 2 : ℝ) * pointMoments x (insert e U) =
            ((1 / 2 : ℝ) * ∑ e ∈ cutEdges f, x e.1 e.2) * pointMoments x U := by
        calc ∑ e ∈ cutEdges f, (1 / 2 : ℝ) * pointMoments x (insert e U)
            = ∑ e ∈ cutEdges f, (1 / 2 : ℝ) * (x e.1 e.2 * pointMoments x U) := by
                refine Finset.sum_congr rfl fun e _ => ?_
                rw [pointMoments_insert x hbin e U]
          _ = (1 / 2 : ℝ) * ∑ e ∈ cutEdges f, x e.1 e.2 * pointMoments x U := by
                rw [Finset.mul_sum]
          _ = (1 / 2 : ℝ) * ((∑ e ∈ cutEdges f, x e.1 e.2) * pointMoments x U) := by
                rw [Finset.sum_mul]
          _ = ((1 / 2 : ℝ) * ∑ e ∈ cutEdges f, x e.1 e.2) * pointMoments x U := by
                ring
      rw [hsum]
      dsimp only [c]
      ring
    rw [hEq]
    exact psd_const_mul hc (psd_pointMoments x hbin d)
  symm U _ i j := by
    rw [pointMoments_insert x hbin (i, j) U, pointMoments_insert x hbin (j, i) U, hx.symm i j]
  diag U _ i := by
    rw [pointMoments_insert x hbin (i, i) U, hx.diag i, zero_mul]
  row_sum U _ i := by
    calc ∑ j : V, pointMoments x (insert (i, j) U)
        = ∑ j : V, x i j * pointMoments x U := by
            refine Finset.sum_congr rfl fun j _ => ?_
            exact pointMoments_insert x hbin (i, j) U
      _ = (∑ j : V, x i j) * pointMoments x U := by
            rw [Finset.sum_mul]
      _ = 2 * pointMoments x U := by
            rw [hx.row_sum i, mul_one]

end Converse

#print axioms eval_nonneg_of_psd
#print axioms eval_insert_nonneg_of_psd
#print axioms eval_insert_le_of_psd
#print axioms feasible_eval
#print axioms norm_and_feasible_eval
#print axioms pointMoments_subtourSOS

end SubtourSquares
