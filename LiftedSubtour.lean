import LiteralLifting

/-!
Lifted symmetric TSP constraints at signed tests.
-/

namespace LiftedSubtour

open LiteralLifting

section Feasible

variable {V : Type*} [Fintype V]

/-- Symmetric TSP constraints at scale `q`. -/
structure feasible (q : ℝ) (x : V → V → ℝ) : Prop where
  nonneg_q : 0 ≤ q
  nonneg_x : ∀ i j : V, 0 ≤ x i j
  le_q : ∀ i j : V, x i j ≤ q
  symm : ∀ i j : V, x i j = x j i
  diag : ∀ i : V, x i i = 0
  row_sum : ∀ i : V, ∑ j : V, x i j = 2 * q
  subtour :
    ∀ f : V → Bool, (∃ a b : V, f a ≠ f b) →
      2 * q ≤ (1 / 2 : ℝ) * ∑ i : V, ∑ j ∈ Finset.univ.filter (fun j => f i ≠ f j), x i j

/-- The zero point obeys `feasible`. -/
theorem feasible_zero : feasible (V := V) 0 (fun _ _ => 0) where
  nonneg_q := le_rfl
  nonneg_x := fun _ _ => le_rfl
  le_q := fun _ _ => le_rfl
  symm := fun _ _ => rfl
  diag := fun _ => rfl
  row_sum := fun _ => by simp
  subtour := fun _ _ => by simp

/-- A finite sum of feasible points obeys `feasible`. -/
theorem feasible_sum {ι : Type*} (s : Finset ι) (q : ι → ℝ) (x : ι → V → V → ℝ)
    (h : ∀ k ∈ s, feasible (q k) (x k)) :
    feasible (∑ k ∈ s, q k) (fun i j => ∑ k ∈ s, x k i j) where
  nonneg_q := Finset.sum_nonneg fun k hk => (h k hk).nonneg_q
  nonneg_x := fun i j => Finset.sum_nonneg fun k hk => (h k hk).nonneg_x i j
  le_q := fun i j => Finset.sum_le_sum fun k hk => (h k hk).le_q i j
  symm := fun i j => Finset.sum_congr rfl fun k hk => (h k hk).symm i j
  diag := fun i => Finset.sum_eq_zero fun k hk => (h k hk).diag i
  row_sum := fun i => by
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk => (h k hk).row_sum i
  subtour := fun f hf => by
    have hsum :
        ∑ k ∈ s, 2 * q k ≤
          ∑ k ∈ s, (1 / 2 : ℝ) *
            ∑ i : V, ∑ j ∈ Finset.univ.filter (fun j => f i ≠ f j), x k i j :=
      Finset.sum_le_sum fun k hk => (h k hk).subtour f hf
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hcomm :
        ∑ k ∈ s, ∑ i : V, ∑ j ∈ Finset.univ.filter (fun j => f i ≠ f j), x k i j =
          ∑ i : V, ∑ j ∈ Finset.univ.filter (fun j => f i ≠ f j), ∑ k ∈ s, x k i j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact Finset.sum_comm
    simpa only [hcomm] using hsum

end Feasible

section EvalReduction

variable {E : Type*} [DecidableEq E]

/-- A negative fixed variable gives zero. -/
theorem eval_cons_fixed (m : Finset E → ℝ) (d : ℕ) {e : E}
    (hfixed : ∀ T : Finset E, T.card ≤ d → m (insert e T) = m T)
    {S : Finset E} {N : List E} (hbudget : S.card + N.length ≤ d) :
    eval m S (e :: N) = 0 := by
  have heq : eval m (insert e S) N = eval m S N := by
    calc eval m (insert e S) N
        = eval (fun T => m (insert e T)) S N := (eval_insert m e S N).symm
      _ = eval m S N := eval_congr fun T hT => hfixed T (le_trans hT hbudget)
  rw [eval, heq, sub_self]

/-- A negative zero variable does not change the signed test. -/
theorem eval_cons_forbidden (m : Finset E → ℝ) (d : ℕ) {e : E}
    (hforb : ∀ T : Finset E, T.card ≤ d → m (insert e T) = 0)
    {S : Finset E} {N : List E} (hbudget : S.card + N.length ≤ d) :
    eval m S (e :: N) = eval m S N := by
  have hzero : eval m (insert e S) N = 0 := by
    calc eval m (insert e S) N
        = eval (fun T => m (insert e T)) S N := (eval_insert m e S N).symm
      _ = eval (fun _ => (0 : ℝ)) S N := eval_congr fun T hT => hforb T (le_trans hT hbudget)
      _ = 0 := eval_zero S N
  rw [eval, hzero, sub_zero]

/-- A negative group member gives a sum on `G.erase e`. -/
theorem eval_cons_group (m : Finset E → ℝ) (d : ℕ) {e : E} {G : Finset E}
    (he : e ∈ G)
    (hdeg : ∀ T : Finset E, T.card ≤ d → ∑ f ∈ G, m (insert f T) = m T)
    {S : Finset E} {N : List E} (hbudget : S.card + N.length ≤ d) :
    eval m S (e :: N) = ∑ f ∈ G.erase e, eval m (insert f S) N := by
  have hsum : eval m S N = ∑ f ∈ G, eval m (insert f S) N := by
    calc eval m S N
        = eval (fun T => ∑ f ∈ G, m (insert f T)) S N :=
            eval_congr fun T hT => (hdeg T (le_trans hT hbudget)).symm
      _ = ∑ f ∈ G, eval (fun T => m (insert f T)) S N := eval_sum G _ S N
      _ = ∑ f ∈ G, eval m (insert f S) N :=
            Finset.sum_congr rfl fun f _ => eval_insert m f S N
  have hsplit := Finset.add_sum_erase G (fun f => eval m (insert f S) N) he
  rw [eval, hsum, ← hsplit, add_sub_cancel_left]

end EvalReduction

section Main

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- All signed tests obey `feasible` when all positive sets obey `feasible`. -/
theorem feasible_eval (m : Finset (V × V) → ℝ) (d : ℕ) (G : V × V → Finset (V × V))
    (hG : ∀ e : V × V,
      (∀ T : Finset (V × V), T.card ≤ d → m (insert e T) = m T) ∨
      (∀ T : Finset (V × V), T.card ≤ d → m (insert e T) = 0) ∨
      (e ∈ G e ∧ ∀ T : Finset (V × V), T.card ≤ d → ∑ f ∈ G e, m (insert f T) = m T))
    (hpos : ∀ S : Finset (V × V), S.card ≤ d →
      feasible (m S) (fun u v => m (insert (u, v) S)))
    (S : Finset (V × V)) (N : List (V × V)) (hbudget : S.card + N.length ≤ d) :
    feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N) := by
  induction N generalizing S with
  | nil =>
    exact hpos S (by simpa using hbudget)
  | cons e N ih =>
    have hS : S.card + N.length ≤ d := by
      simp only [List.length_cons] at hbudget
      omega
    have hS_ins : ∀ u v : V, (insert (u, v) S).card + N.length ≤ d := by
      intro u v
      have hcard := Finset.card_insert_le (u, v) S
      simp only [List.length_cons] at hbudget
      omega
    rcases hG e with hfixed | hforb | ⟨heG, hdeg⟩
    · have hq : eval m S (e :: N) = 0 := eval_cons_fixed m d hfixed hS
      have hx : (fun u v => eval m (insert (u, v) S) (e :: N)) = fun _ _ => 0 := by
        funext u v
        exact eval_cons_fixed m d hfixed (hS_ins u v)
      rw [hq, hx]
      exact feasible_zero
    · have hq : eval m S (e :: N) = eval m S N := eval_cons_forbidden m d hforb hS
      have hx : (fun u v => eval m (insert (u, v) S) (e :: N)) =
          fun u v => eval m (insert (u, v) S) N := by
        funext u v
        exact eval_cons_forbidden m d hforb (hS_ins u v)
      rw [hq, hx]
      exact ih S hS
    · have hq : eval m S (e :: N) = ∑ f ∈ (G e).erase e, eval m (insert f S) N :=
        eval_cons_group m d heG hdeg hS
      have hx : (fun u v => eval m (insert (u, v) S) (e :: N)) =
          fun u v => ∑ f ∈ (G e).erase e, eval m (insert (u, v) (insert f S)) N := by
        funext u v
        rw [eval_cons_group m d heG hdeg (hS_ins u v)]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.insert_comm]
      rw [hq, hx]
      refine feasible_sum ((G e).erase e) (fun f => eval m (insert f S) N)
        (fun f u v => eval m (insert (u, v) (insert f S)) N) ?_
      intro f _
      exact ih (insert f S) (by
        have hcard := Finset.card_insert_le f S
        simp only [List.length_cons] at hbudget
        omega)

#print axioms feasible_eval

end Main

end LiftedSubtour
