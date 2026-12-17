import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic

/-!
Sherali-Adams negative literal replacement for linear inequalities.
-/

namespace LiteralLifting

section Eval

variable {E : Type*} [DecidableEq E]

/-- Signed test of `F` at positive set `S` and negative list `N`. -/
def eval (F : Finset E → ℝ) (S : Finset E) : List E → ℝ
  | [] => F S
  | e :: N => eval F S N - eval F (insert e S) N

theorem eval_zero (S : Finset E) (N : List E) :
    eval (fun _ => (0 : ℝ)) S N = 0 := by
  induction N generalizing S with
  | nil => rfl
  | cons e N ih => simp [eval, ih]

theorem eval_add (F₁ F₂ : Finset E → ℝ) (S : Finset E) (N : List E) :
    eval (fun T => F₁ T + F₂ T) S N = eval F₁ S N + eval F₂ S N := by
  induction N generalizing S with
  | nil => rfl
  | cons e N ih =>
    simp only [eval, ih]
    exact add_sub_add_comm _ _ _ _

theorem eval_sub (F₁ F₂ : Finset E → ℝ) (S : Finset E) (N : List E) :
    eval (fun T => F₁ T - F₂ T) S N = eval F₁ S N - eval F₂ S N := by
  induction N generalizing S with
  | nil => rfl
  | cons e N ih =>
    simp only [eval, ih]
    exact sub_sub_sub_comm _ _ _ _

theorem eval_const_mul (c : ℝ) (F : Finset E → ℝ) (S : Finset E) (N : List E) :
    eval (fun T => c * F T) S N = c * eval F S N := by
  induction N generalizing S with
  | nil => rfl
  | cons e N ih =>
    simp only [eval, ih]
    exact (mul_sub c _ _).symm

theorem eval_sum {ι : Type*} (s : Finset ι) (F : ι → Finset E → ℝ) (S : Finset E) (N : List E) :
    eval (fun T => ∑ i ∈ s, F i T) S N = ∑ i ∈ s, eval (F i) S N := by
  induction N generalizing S with
  | nil => rfl
  | cons e N ih =>
    simp only [eval, ih, Finset.sum_sub_distrib]

theorem eval_insert (F : Finset E → ℝ) (f : E) (S : Finset E) (N : List E) :
    eval (fun T => F (insert f T)) S N = eval F (insert f S) N := by
  induction N generalizing S with
  | nil => rfl
  | cons e N ih =>
    simp only [eval, ih, Finset.insert_comm]

theorem eval_congr {F₁ F₂ : Finset E → ℝ} {S : Finset E} {N : List E}
    (h : ∀ T : Finset E, T.card ≤ S.card + N.length → F₁ T = F₂ T) :
    eval F₁ S N = eval F₂ S N := by
  induction N generalizing S with
  | nil => exact h S (by simp)
  | cons e N ih =>
    simp only [eval]
    rw [ih (fun T hT => h T (by simp only [List.length_cons]; omega))]
    rw [ih (fun T hT => h T (by
      have hcard := Finset.card_insert_le e S
      simp only [List.length_cons]
      omega))]

end Eval

section LiftedInequality

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Linear inequality value on moment `m` at variable set `S`. -/
def liftedIneq (m : Finset E → ℝ) (constant : ℝ) (coeff : E → ℝ) (S : Finset E) : ℝ :=
  constant * m S + ∑ e : E, coeff e * m (insert e S)

/-- The degree identity writes `liftedIneq` as a sum on the group. -/
theorem liftedIneq_eq_sum_group (m : Finset E → ℝ) (constant : ℝ) (coeff : E → ℝ) (d : ℕ)
    (G : Finset E) (hG : ∀ T : Finset E, T.card ≤ d → ∑ f ∈ G, m (insert f T) = m T)
    {T : Finset E} (hT : T.card + 1 ≤ d) :
    liftedIneq m constant coeff T = ∑ f ∈ G, liftedIneq m constant coeff (insert f T) := by
  unfold liftedIneq
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hG T (by omega)]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro e' _
  rw [← Finset.mul_sum]
  have hcard : (insert e' T).card ≤ d := le_trans (Finset.card_insert_le e' T) hT
  have hsum : ∑ f ∈ G, m (insert e' (insert f T)) = m (insert e' T) := by
    calc ∑ f ∈ G, m (insert e' (insert f T))
        = ∑ f ∈ G, m (insert f (insert e' T)) := by
            refine Finset.sum_congr rfl ?_
            intro f _
            rw [Finset.insert_comm]
      _ = m (insert e' T) := hG (insert e' T) hcard
  rw [hsum]

/-- The same sum formula applies to signed tests. -/
theorem eval_liftedIneq_eq_sum_group (m : Finset E → ℝ) (constant : ℝ) (coeff : E → ℝ) (d : ℕ)
    (G : Finset E) (hG : ∀ T : Finset E, T.card ≤ d → ∑ f ∈ G, m (insert f T) = m T)
    {S : Finset E} {N : List E} (hbudget : S.card + N.length + 1 ≤ d) :
    eval (liftedIneq m constant coeff) S N =
      ∑ f ∈ G, eval (liftedIneq m constant coeff) (insert f S) N := by
  calc eval (liftedIneq m constant coeff) S N
      = eval (fun T => ∑ f ∈ G, liftedIneq m constant coeff (insert f T)) S N := by
          refine eval_congr ?_
          intro T hT
          exact liftedIneq_eq_sum_group m constant coeff d G hG (by omega)
    _ = ∑ f ∈ G, eval (fun T => liftedIneq m constant coeff (insert f T)) S N :=
          eval_sum G _ S N
    _ = ∑ f ∈ G, eval (liftedIneq m constant coeff) (insert f S) N := by
          refine Finset.sum_congr rfl ?_
          intro f _
          exact eval_insert _ f S N

/-- Replace a negative group member with a sum on `G.erase e`. -/
theorem eval_liftedIneq_cons_group (m : Finset E → ℝ) (constant : ℝ) (coeff : E → ℝ) (d : ℕ)
    {e : E} {G : Finset E} (he : e ∈ G)
    (hG : ∀ T : Finset E, T.card ≤ d → ∑ f ∈ G, m (insert f T) = m T)
    {S : Finset E} {N : List E} (hbudget : S.card + (e :: N).length ≤ d) :
    eval (liftedIneq m constant coeff) S (e :: N) =
      ∑ f ∈ G.erase e, eval (liftedIneq m constant coeff) (insert f S) N := by
  have hbudget' : S.card + N.length + 1 ≤ d := by simpa only [List.length_cons] using hbudget
  have hsum := eval_liftedIneq_eq_sum_group m constant coeff d G hG hbudget'
  have hsplit := Finset.add_sum_erase G
    (fun f => eval (liftedIneq m constant coeff) (insert f S) N) he
  rw [eval, hsum, ← hsplit, add_sub_cancel_left]

/-- Each signed test of `liftedIneq` is `≥ 0` when all variables have group identities. -/
theorem eval_liftedIneq_nonneg (m : Finset E → ℝ) (constant : ℝ) (coeff : E → ℝ) (d : ℕ)
    (G : E → Finset E) (hmem : ∀ e : E, e ∈ G e)
    (hdeg : ∀ e : E, ∀ S : Finset E, S.card ≤ d → ∑ f ∈ G e, m (insert f S) = m S)
    (hL : ∀ S : Finset E, S.card ≤ d → 0 ≤ liftedIneq m constant coeff S)
    (S : Finset E) (N : List E) (hbudget : S.card + N.length ≤ d) :
    0 ≤ eval (liftedIneq m constant coeff) S N := by
  induction N generalizing S with
  | nil =>
    exact hL S (by simpa using hbudget)
  | cons e N ih =>
    rw [eval_liftedIneq_cons_group m constant coeff d (hmem e) (hdeg e) hbudget]
    refine Finset.sum_nonneg ?_
    intro f _
    exact ih (insert f S) (by
      have hcard := Finset.card_insert_le f S
      simp only [List.length_cons] at hbudget
      omega)

/-- Moments of degree at most `d` force the value of `e` to one. -/
def IsFixed (m : Finset E → ℝ) (d : ℕ) (e : E) : Prop :=
  ∀ S : Finset E, S.card ≤ d → m (insert e S) = m S

/-- Moments of degree at most `d` force the value of `e` to zero. -/
def IsForbidden (m : Finset E → ℝ) (d : ℕ) (e : E) : Prop :=
  ∀ S : Finset E, S.card ≤ d → m (insert e S) = 0

/-- The group of `e` satisfies the degree identity through `d`. -/
def InGroup (m : Finset E → ℝ) (d : ℕ) (e : E) (G : Finset E) : Prop :=
  e ∈ G ∧ ∀ S : Finset E, S.card ≤ d → ∑ f ∈ G, m (insert f S) = m S

/-- Each variable has value one, value zero, or a group identity. -/
def VarAdmissible (m : Finset E → ℝ) (d : ℕ) (e : E) : Prop :=
  IsFixed m d e ∨ IsForbidden m d e ∨ ∃ G : Finset E, InGroup m d e G

/-- A negative fixed variable gives zero. -/
theorem eval_liftedIneq_cons_fixed (m : Finset E → ℝ) (constant : ℝ) (coeff : E → ℝ) (d : ℕ)
    {e : E} (hfixed : IsFixed m d e)
    {S : Finset E} {N : List E} (hbudget : S.card + (e :: N).length ≤ d) :
    eval (liftedIneq m constant coeff) S (e :: N) = 0 := by
  have hG : ∀ T : Finset E, T.card ≤ d → ∑ f ∈ ({e} : Finset E), m (insert f T) = m T := by
    intro T hT
    simpa using hfixed T hT
  have h := eval_liftedIneq_cons_group m constant coeff d (Finset.mem_singleton_self e) hG hbudget
  simpa using h

/-- If the value of `e` is zero, `liftedIneq` at `insert e T` is zero. -/
theorem liftedIneq_insert_forbidden (m : Finset E → ℝ) (constant : ℝ) (coeff : E → ℝ) (d : ℕ)
    {e : E} (hforb : IsForbidden m d e)
    {T : Finset E} (hT : T.card + 1 ≤ d) :
    liftedIneq m constant coeff (insert e T) = 0 := by
  unfold liftedIneq
  rw [hforb T (by omega), mul_zero, zero_add]
  refine Finset.sum_eq_zero ?_
  intro e' _
  have hcard : (insert e' T).card ≤ d := le_trans (Finset.card_insert_le e' T) hT
  rw [Finset.insert_comm, hforb (insert e' T) hcard, mul_zero]

/-- A negative literal for a zero variable keeps the signed test unchanged. -/
theorem eval_liftedIneq_cons_forbidden (m : Finset E → ℝ) (constant : ℝ) (coeff : E → ℝ) (d : ℕ)
    {e : E} (hforb : IsForbidden m d e)
    {S : Finset E} {N : List E} (hbudget : S.card + (e :: N).length ≤ d) :
    eval (liftedIneq m constant coeff) S (e :: N) =
      eval (liftedIneq m constant coeff) S N := by
  have hzero : eval (liftedIneq m constant coeff) (insert e S) N = 0 := by
    calc eval (liftedIneq m constant coeff) (insert e S) N
        = eval (fun T => liftedIneq m constant coeff (insert e T)) S N :=
            (eval_insert _ e S N).symm
      _ = eval (fun _ => (0 : ℝ)) S N := by
            refine eval_congr ?_
            intro T hT
            simp only [List.length_cons] at hbudget
            exact liftedIneq_insert_forbidden m constant coeff d hforb (by omega)
      _ = 0 := eval_zero S N
  rw [eval, hzero, sub_zero]

/-- Each signed test of `liftedIneq` is `≥ 0` when each negative literal is admissible. -/
theorem eval_liftedIneq_nonneg_variant (m : Finset E → ℝ) (constant : ℝ) (coeff : E → ℝ) (d : ℕ)
    (hL : ∀ S : Finset E, S.card ≤ d → 0 ≤ liftedIneq m constant coeff S)
    (S : Finset E) (N : List E)
    (hvar : ∀ e ∈ N, VarAdmissible m d e)
    (hbudget : S.card + N.length ≤ d) :
    0 ≤ eval (liftedIneq m constant coeff) S N := by
  induction N generalizing S with
  | nil =>
    exact hL S (by simpa using hbudget)
  | cons e N ih =>
    have hrest : ∀ e' ∈ N, VarAdmissible m d e' :=
      fun e' he' => hvar e' (List.mem_cons_of_mem e he')
    rcases hvar e List.mem_cons_self with hfixed | hforb | ⟨G, heG, hdeg⟩
    · rw [eval_liftedIneq_cons_fixed m constant coeff d hfixed hbudget]
    · rw [eval_liftedIneq_cons_forbidden m constant coeff d hforb hbudget]
      exact ih S hrest (by simp only [List.length_cons] at hbudget; omega)
    · rw [eval_liftedIneq_cons_group m constant coeff d heG hdeg hbudget]
      refine Finset.sum_nonneg ?_
      intro f _
      exact ih (insert f S) hrest (by
        have hcard := Finset.card_insert_le f S
        simp only [List.length_cons] at hbudget
        omega)

#print axioms eval_liftedIneq_nonneg
#print axioms eval_liftedIneq_nonneg_variant

end LiftedInequality

end LiteralLifting
