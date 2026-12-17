import LiteralLifting
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
Each set gives a square-free monomial. The Boolean identity `x_e² = x_e`
makes set union the product of two monomials.
The literals `x_e` and `1 - x_e` are idempotent. Thus a signed test of degree `d`
is its own square in the moment matrix.
-/

namespace Localizing

open LiteralLifting

section PSD

variable {E : Type*} [DecidableEq E]

/-- Positive semidefinite condition on the moment matrix of `M` through degree `d`. -/
def PSD (d : ℕ) (M : Finset E → ℝ) : Prop :=
  ∀ (T : Type) [Fintype T] (S : T → Finset E) (y : T → ℝ),
    (∀ i, (S i).card ≤ d) →
    0 ≤ ∑ i : T, ∑ j : T, y i * y j * M (S i ∪ S j)

/-- The `PSD` tests on `Fin n` suffice for all finite types in `Type 0`. -/
theorem psd_iff_fin (d : ℕ) (M : Finset E → ℝ) :
    PSD d M ↔
      ∀ (n : ℕ) (S : Fin n → Finset E) (y : Fin n → ℝ),
        (∀ i, (S i).card ≤ d) →
        0 ≤ ∑ i : Fin n, ∑ j : Fin n, y i * y j * M (S i ∪ S j) := by
  constructor
  · intro hM n S y hS
    exact hM (Fin n) S y hS
  · intro hM T _ S y hS
    let e : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
    have hfin := hM (Fintype.card T) (S ∘ e.symm) (y ∘ e.symm) (fun i => hS (e.symm i))
    have hsum :
        (∑ i : Fin (Fintype.card T), ∑ j : Fin (Fintype.card T),
            y (e.symm i) * y (e.symm j) * M (S (e.symm i) ∪ S (e.symm j))) =
          ∑ i : T, ∑ j : T, y i * y j * M (S i ∪ S j) := by
      rw [Equiv.sum_comp e.symm (fun i => ∑ j : Fin (Fintype.card T),
        y i * y (e.symm j) * M (S i ∪ S (e.symm j)))]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact Equiv.sum_comp e.symm (fun j => y i * y j * M (S i ∪ S j))
    simpa only [Function.comp_apply, hsum] using hfin

/-- `PSD` is monotone in the degree bound `d`. -/
theorem psd_mono {d₁ d₂ : ℕ} {M : Finset E → ℝ} (hd : d₁ ≤ d₂) (hM : PSD d₂ M) :
    PSD d₁ M :=
  fun T _ S y hS => hM T S y fun i => le_trans (hS i) hd

/-- A `PSD d` functional is nonnegative on each set of size at most `d`. -/
theorem psd_nonneg {d : ℕ} {M : Finset E → ℝ} (hM : PSD d M)
    {S : Finset E} (hS : S.card ≤ d) :
    0 ≤ M S := by
  have h := hM Unit (fun _ => S) (fun _ => 1) (fun _ => hS)
  simpa using h

/-- A positive shift by `x_e` keeps `PSD` and decreases the degree bound by one. -/
theorem psd_insert {d : ℕ} {M : Finset E → ℝ} (hM : PSD (d + 1) M) (e : E) :
    PSD d (fun U => M (insert e U)) := by
  intro T _ S y hS
  have hS' : ∀ i : T, (insert e (S i)).card ≤ d + 1 := fun i =>
    le_trans (Finset.card_insert_le e (S i)) (Nat.add_le_add_right (hS i) 1)
  have h := hM T (fun i => insert e (S i)) y hS'
  have hEq :
      (∑ i : T, ∑ j : T, y i * y j * M (insert e (S i) ∪ insert e (S j))) =
        ∑ i : T, ∑ j : T, y i * y j * M (insert e (S i ∪ S j)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.insert_union, Finset.union_insert, Finset.insert_idem]
  rwa [hEq] at h

/-- A negative shift by `1 - x_e` keeps `PSD` and decreases the degree bound by one. -/
theorem psd_sub_insert {d : ℕ} {M : Finset E → ℝ} (hM : PSD (d + 1) M) (e : E) :
    PSD d (fun U => M U - M (insert e U)) := by
  intro T _ S y hS
  let S' : Bool × T → Finset E := fun p => if p.1 then insert e (S p.2) else S p.2
  let y' : Bool × T → ℝ := fun p => if p.1 then -y p.2 else y p.2
  have hS' : ∀ p : Bool × T, (S' p).card ≤ d + 1 := by
    rintro ⟨b, i⟩
    cases b
    · exact Nat.le_succ_of_le (hS i)
    · exact le_trans (Finset.card_insert_le e (S i)) (Nat.add_le_add_right (hS i) 1)
  have h := hM (Bool × T) S' y' hS'
  have hEq :
      (∑ a : Bool × T, ∑ b : Bool × T, y' a * y' b * M (S' a ∪ S' b)) =
        ∑ i : T, ∑ j : T, y i * y j * (M (S i ∪ S j) - M (insert e (S i ∪ S j))) := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hinner :
        (∑ a₁ : Bool, ∑ b : Bool × T, y' (a₁, i) * y' b * M (S' (a₁, i) ∪ S' b)) =
          ∑ j : T, ∑ a₁ : Bool, ∑ b₁ : Bool,
            y' (a₁, i) * y' (b₁, j) * M (S' (a₁, i) ∪ S' (b₁, j)) := by
      trans ∑ a₁ : Bool, ∑ j : T, ∑ b₁ : Bool,
          y' (a₁, i) * y' (b₁, j) * M (S' (a₁, i) ∪ S' (b₁, j))
      · refine Finset.sum_congr rfl fun a₁ _ => ?_
        exact Fintype.sum_prod_type_right _
      · exact Finset.sum_comm
    rw [hinner]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fintype.sum_bool, S', y', ↓reduceIte, Bool.false_eq_true,
      Finset.insert_union, Finset.union_insert, Finset.insert_idem]
    ring
  rwa [hEq] at h

end PSD

section SignedTests

variable {E : Type*} [DecidableEq E]

/-- Union with a fixed set commutes with `LiteralLifting.eval`. -/
theorem eval_union (F : Finset E → ℝ) (A S : Finset E) (N : List E) :
    eval (fun U => F (A ∪ U)) S N = eval F (A ∪ S) N := by
  induction N generalizing S with
  | nil => rfl
  | cons e N ih =>
    simp only [eval, ih, Finset.union_insert]

/-- A shift of `M` by a positive set `S` keeps `PSD` and decreases the degree bound by `S.card`. -/
theorem psd_union {d : ℕ} {M : Finset E → ℝ} (S : Finset E) (hM : PSD (d + S.card) M) :
    PSD d (fun U => M (S ∪ U)) := by
  induction S using Finset.induction_on generalizing d M with
  | empty =>
    simpa using hM
  | @insert e S he ih =>
    rw [Finset.card_insert_of_not_mem he, ← Nat.add_assoc] at hM
    have hstep : PSD (d + S.card) (fun U => M (insert e U)) := psd_insert hM e
    have hrec := ih hstep
    have hEq : (fun U => M (insert e (S ∪ U))) = fun U => M (insert e S ∪ U) := by
      funext U
      rw [Finset.insert_union]
    rwa [hEq] at hrec

/-- A negative list `N` keeps `PSD` and decreases the degree bound by `N.length`. -/
theorem psd_eval {d : ℕ} {M : Finset E → ℝ} (N : List E) (hM : PSD (d + N.length) M) :
    PSD d (fun U => eval M U N) := by
  induction N generalizing d M with
  | nil =>
    simpa [eval] using hM
  | cons e N ih =>
    rw [List.length_cons, ← Nat.add_assoc] at hM
    have hstep : PSD (d + N.length) (fun U => M U - M (insert e U)) := psd_sub_insert hM e
    have hrec := ih hstep
    have hEq :
        (fun U => eval (fun V => M V - M (insert e V)) U N) =
          fun U => eval M U (e :: N) := by
      funext U
      rw [eval_sub, eval_insert, eval]
    rwa [hEq] at hrec

/-- The localizing functional of `M` at positive set `S` and negative list `N` keeps `PSD`. -/
theorem psd_localize {d : ℕ} {M : Finset E → ℝ} (S : Finset E) (N : List E)
    (hM : PSD (d + S.card + N.length) M) :
    PSD d (fun U => eval M (S ∪ U) N) :=
  psd_union S (psd_eval N hM)

/-- Each signed Sherali–Adams test of degree at most `d` is nonnegative for a `PSD d` functional. -/
theorem psd_eval_nonneg {d : ℕ} {M : Finset E → ℝ} (hM : PSD d M)
    (S : Finset E) (N : List E) (hbudget : S.card + N.length ≤ d) :
    0 ≤ eval M S N :=
  psd_nonneg (psd_eval N (psd_mono hbudget hM)) le_rfl

end SignedTests

section LinearForms

variable {E : Type*} [DecidableEq E]

/-- The linear residual of a moment functional. -/
def linearResidual (m : Finset E → ℝ) (constant : ℝ) (s : Finset E) (coeff : E → ℝ)
    (U : Finset E) : ℝ :=
  constant * m U + ∑ e ∈ s, coeff e * m (insert e U)

/-- Signed test of `linearResidual` splits into a linear combination of signed tests of `m`. -/
theorem eval_linearResidual (m : Finset E → ℝ) (constant : ℝ) (s : Finset E) (coeff : E → ℝ)
    (S : Finset E) (N : List E) :
    eval (linearResidual m constant s coeff) S N =
      constant * eval m S N + ∑ e ∈ s, coeff e * eval m (insert e S) N := by
  unfold linearResidual
  rw [eval_add, eval_const_mul, eval_sum]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [eval_const_mul, eval_insert]

/-- A `PSD d` linear residual gives nonnegative signed tests through budget `d`. -/
theorem psd_linearResidual_eval_nonneg {d : ℕ} {m : Finset E → ℝ} {constant : ℝ}
    {s : Finset E} {coeff : E → ℝ}
    (hR : PSD d (linearResidual m constant s coeff))
    (S : Finset E) (N : List E) (hbudget : S.card + N.length ≤ d) :
    0 ≤ constant * eval m S N + ∑ e ∈ s, coeff e * eval m (insert e S) N := by
  rw [← eval_linearResidual]
  exact psd_eval_nonneg hR S N hbudget

/-- If `F - G` is `PSD d`, then `eval G S N ≤ eval F S N` through budget `d`. -/
theorem psd_sub_eval_le {d : ℕ} {F G : Finset E → ℝ}
    (hFG : PSD d (fun U => F U - G U))
    (S : Finset E) (N : List E) (hbudget : S.card + N.length ≤ d) :
    eval G S N ≤ eval F S N := by
  have h := psd_eval_nonneg hFG S N hbudget
  rw [eval_sub] at h
  exact sub_nonneg.mp h

/-- A `PSD d` residual for a linear lower bound gives that bound on signed tests. -/
theorem psd_linearLower_eval {d : ℕ} {m : Finset E → ℝ} {rhs : ℝ}
    {s : Finset E} {coeff : E → ℝ}
    (hR : PSD d (fun U => (∑ e ∈ s, coeff e * m (insert e U)) - rhs * m U))
    (S : Finset E) (N : List E) (hbudget : S.card + N.length ≤ d) :
    rhs * eval m S N ≤ ∑ e ∈ s, coeff e * eval m (insert e S) N := by
  have h := psd_sub_eval_le hR S N hbudget
  rw [eval_const_mul, eval_sum] at h
  refine le_trans h (le_of_eq ?_)
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [eval_const_mul, eval_insert]

/-- A `PSD d` residual for a finite sum of monomials gives nonnegative signed tests. -/
theorem psd_monomialSum_eval_nonneg {ι : Type*} {d : ℕ} {m : Finset E → ℝ}
    (s : Finset ι) (c : ι → ℝ) (A : ι → Finset E)
    (hR : PSD d (fun U => ∑ i ∈ s, c i * m (A i ∪ U)))
    (S : Finset E) (N : List E) (hbudget : S.card + N.length ≤ d) :
    0 ≤ ∑ i ∈ s, c i * eval m (A i ∪ S) N := by
  have h := psd_eval_nonneg hR S N hbudget
  rw [eval_sum] at h
  refine le_trans h (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_const_mul, eval_union]

end LinearForms

section LiftedIneq

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Signed test of `LiteralLifting.liftedIneq` splits into a linear combination of signed tests of `m`. -/
theorem eval_liftedIneq (m : Finset E → ℝ) (constant : ℝ) (coeff : E → ℝ)
    (S : Finset E) (N : List E) :
    eval (liftedIneq m constant coeff) S N =
      constant * eval m S N + ∑ e : E, coeff e * eval m (insert e S) N :=
  eval_linearResidual m constant Finset.univ coeff S N

/-- If `LiteralLifting.liftedIneq` is `PSD d`, its signed tests are nonnegative through budget `d`. -/
theorem psd_liftedIneq_eval_nonneg {d : ℕ} {m : Finset E → ℝ} {constant : ℝ} {coeff : E → ℝ}
    (hL : PSD d (liftedIneq m constant coeff))
    (S : Finset E) (N : List E) (hbudget : S.card + N.length ≤ d) :
    0 ≤ constant * eval m S N + ∑ e : E, coeff e * eval m (insert e S) N :=
  psd_linearResidual_eval_nonneg hL S N hbudget

end LiftedIneq

#print axioms psd_iff_fin
#print axioms psd_insert
#print axioms psd_sub_insert
#print axioms psd_eval
#print axioms psd_localize
#print axioms psd_eval_nonneg
#print axioms psd_linearResidual_eval_nonneg
#print axioms psd_linearLower_eval
#print axioms psd_monomialSum_eval_nonneg
#print axioms psd_liftedIneq_eval_nonneg

end Localizing
