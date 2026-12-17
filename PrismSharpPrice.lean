import PrismPrice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Lower bound on an odd two-layer prism at signed budget `d` without fixed vertical edges.
-/

namespace PrismSharpPrice

open LiteralLifting LiftedSubtour PrismSigned PrismDefect PrismPrice

section Definitions

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Child arc set with the horizontal arc from `u` to `v` on layer `b`. -/
def horizChild (b : Bool) (S : Finset (P I × P I)) (u v : I) : Finset (P I × P I) :=
  insert (horizArc b u v) S

/-- Diagonal and external horizontal weight at index `i` for subset `R`. -/
def boundary (m : Finset (P I × P I) → ℝ) (b : Bool)
    (S : Finset (P I × P I)) (R : Finset I) (i : I) : ℝ :=
  diag m b S i + ∑ w ∈ Rᶜ, horiz m b S i w

/-- Sum of conditional vertical gaps at `u` on the boundary arcs of `i`. -/
def boundaryVertGap (m : Finset (P I × P I) → ℝ) (b : Bool)
    (S : Finset (P I × P I)) (R : Finset I) (i u : I) : ℝ :=
  (∑ j ∈ Finset.univ.erase i, eval m (insert (diagArc b i j) S) [vertArc b u]) +
    ∑ w ∈ Rᶜ, eval m (insert (horizArc b i w) S) [vertArc b u]

/-- Recursive vertical-gap coefficient at depth `k`. -/
noncomputable def priceCoeff : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
      let a := priceCoeff k
      ((4 * (k : ℝ) + 4) * a + 2 * max (2 - a) 0 - 1) / (2 * (k : ℝ) + 3)

end Definitions

section PriceCoeffBounds

/-- At depth `0`, `priceCoeff 0` equals `0`. -/
theorem priceCoeff_zero : priceCoeff 0 = 0 := rfl

/-- At depth `1`, `priceCoeff 1` equals `1`. -/
theorem priceCoeff_one : priceCoeff 1 = 1 := by
  simp [priceCoeff]
  norm_num

/-- At depth `2`, `priceCoeff 2` equals `9 / 5`. -/
theorem priceCoeff_two : priceCoeff 2 = 9 / 5 := by
  rw [priceCoeff, priceCoeff_one]
  norm_num

/-- At depth `3`, `priceCoeff 3` equals `3`. -/
theorem priceCoeff_three : priceCoeff 3 = 3 := by
  rw [priceCoeff, priceCoeff_two]
  norm_num

/-- For `1 ≤ k`, `priceCoeff k` is `1` or more. -/
theorem priceCoeff_ge_one {k : ℕ} (hk : 1 ≤ k) : (1 : ℝ) ≤ priceCoeff k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [priceCoeff_one]
    | succ k' =>
      have ha : (1 : ℝ) ≤ priceCoeff (k' + 1) := ih (Nat.succ_le_succ (Nat.zero_le k'))
      have hden : (0 : ℝ) < 2 * ((k' + 1 : ℕ) : ℝ) + 3 := by positivity
      have hmax : (0 : ℝ) ≤ max (2 - priceCoeff (k' + 1)) 0 := le_max_right _ _
      rw [priceCoeff, le_div_iff₀ hden]
      nlinarith

/-- For each `k`, `priceCoeff k` is `0` or more. -/
theorem priceCoeff_nonneg (k : ℕ) : (0 : ℝ) ≤ priceCoeff k := by
  cases k with
  | zero => simp [priceCoeff]
  | succ k => exact le_trans zero_le_one (priceCoeff_ge_one (Nat.succ_le_succ (Nat.zero_le k)))

/-- For `3 ≤ k`, `priceCoeff k` is `2` or more. -/
theorem priceCoeff_ge_two {k : ℕ} (hk : 3 ≤ k) : (2 : ℝ) ≤ priceCoeff k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h3 : k = 2
    · subst h3
      rw [priceCoeff_three]
      norm_num
    · have hk3 : 3 ≤ k := by omega
      have ha : (2 : ℝ) ≤ priceCoeff k := ih hk3
      have hden : (0 : ℝ) < 2 * (k : ℝ) + 3 := by positivity
      have hmax : max (2 - priceCoeff k) 0 = 0 := max_eq_right (by linarith)
      rw [priceCoeff, hmax, mul_zero, add_zero, le_div_iff₀ hden]
      have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      nlinarith

/-- For `d ≤ 2`, `priceCoeff d` is `2` or less. -/
theorem priceCoeff_le_two_of_le_two {d : ℕ} (hd : d ≤ 2) : priceCoeff d ≤ 2 := by
  interval_cases d
  · rw [priceCoeff_zero]; norm_num
  · rw [priceCoeff_one]; norm_num
  · rw [priceCoeff_two]; norm_num

/-- For `1 ≤ d`, `priceCoeff d` is `2 ^ (d - 1)` or less. -/
theorem priceCoeff_le_two_pow {d : ℕ} (hd : 1 ≤ d) : priceCoeff d ≤ (2 : ℝ) ^ (d - 1) := by
  induction d with
  | zero => omega
  | succ d ih =>
    match d with
    | 0 =>
      rw [priceCoeff_one]
      norm_num
    | 1 =>
      rw [priceCoeff_two]
      norm_num
    | 2 =>
      rw [priceCoeff_three]
      norm_num
    | d' + 3 =>
      have ha_le : priceCoeff (d' + 3) ≤ (2 : ℝ) ^ (d' + 2) := ih (by omega)
      have ha_ge : (2 : ℝ) ≤ priceCoeff (d' + 3) := priceCoeff_ge_two (by omega)
      have hmax : max (2 - priceCoeff (d' + 3)) 0 = 0 := max_eq_right (by linarith)
      have hden : (0 : ℝ) < 2 * ((d' + 3 : ℕ) : ℝ) + 3 := by positivity
      rw [priceCoeff, hmax, mul_zero, add_zero, div_le_iff₀ hden]
      have hpow : (2 : ℝ) ^ (d' + 3) = 2 * (2 : ℝ) ^ (d' + 2) := by
        rw [pow_succ']
      have hpow_pos : (0 : ℝ) ≤ (2 : ℝ) ^ (d' + 2) := by positivity
      have hcast : ((d' + 3 : ℕ) : ℝ) = (d' : ℝ) + 3 := by push_cast; ring
      change (4 * ((d' + 3 : ℕ) : ℝ) + 4) * priceCoeff (d' + 3) - 1 ≤
        (2 : ℝ) ^ (d' + 3) * (2 * ((d' + 3 : ℕ) : ℝ) + 3)
      rw [hpow, hcast]
      nlinarith

/-- For each `d`, `priceCoeff d` obeys the factorial bound. -/
theorem priceCoeff_le_factorial (d : ℕ) :
    priceCoeff d ≤
      (8 : ℝ) ^ d * (Nat.factorial d : ℝ) ^ 2 / (Nat.factorial (2 * d + 1) : ℝ) := by
  induction d with
  | zero =>
    rw [priceCoeff_zero]
    norm_num
  | succ d ih =>
    match d with
    | 0 =>
      rw [priceCoeff_one]
      norm_num [Nat.factorial]
    | 1 =>
      rw [priceCoeff_two]
      norm_num [Nat.factorial]
    | 2 =>
      rw [priceCoeff_three]
      norm_num [Nat.factorial]
    | d' + 3 =>
      set k : ℕ := d' + 3
      have ha_ge : (2 : ℝ) ≤ priceCoeff k := priceCoeff_ge_two (by omega)
      have hmax : max (2 - priceCoeff k) 0 = 0 := max_eq_right (by linarith)
      have hden : (0 : ℝ) < 2 * (k : ℝ) + 3 := by positivity
      have hstep :
          (8 : ℝ) ^ (k + 1) * (Nat.factorial (k + 1) : ℝ) ^ 2 /
            (Nat.factorial (2 * (k + 1) + 1) : ℝ) =
          (4 * (k : ℝ) + 4) / (2 * (k : ℝ) + 3) *
            ((8 : ℝ) ^ k * (Nat.factorial k : ℝ) ^ 2 / (Nat.factorial (2 * k + 1) : ℝ)) := by
        have hfac1 : (Nat.factorial (k + 1) : ℝ) = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
          rw [Nat.factorial_succ]
          push_cast
          ring
        have hfac2 :
            (Nat.factorial (2 * (k + 1) + 1) : ℝ) =
              (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 2) * (Nat.factorial (2 * k + 1) : ℝ) := by
          have h1 : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
          have h2 : 2 * k + 2 = (2 * k + 1) + 1 := by omega
          rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ]
          push_cast
          ring
        have hne1 : (Nat.factorial (2 * k + 1) : ℝ) ≠ 0 := by positivity
        have hne2 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
        have hne3 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
        rw [pow_succ, hfac1, hfac2]
        field_simp [hne1, hne2, hne3]
        ring
      rw [priceCoeff, hmax, mul_zero, add_zero, hstep]
      have hcoeff : (0 : ℝ) ≤ (4 * (k : ℝ) + 4) / (2 * (k : ℝ) + 3) := by positivity
      calc ((4 * (k : ℝ) + 4) * priceCoeff k - 1) / (2 * (k : ℝ) + 3)
          ≤ ((4 * (k : ℝ) + 4) * priceCoeff k) / (2 * (k : ℝ) + 3) := by
            exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hden)
        _ = (4 * (k : ℝ) + 4) / (2 * (k : ℝ) + 3) * priceCoeff k := by
            ring
        _ ≤ (4 * (k : ℝ) + 4) / (2 * (k : ℝ) + 3) *
              ((8 : ℝ) ^ k * (Nat.factorial k : ℝ) ^ 2 / (Nat.factorial (2 * k + 1) : ℝ)) := by
            exact mul_le_mul_of_nonneg_left ih hcoeff

end PriceCoeffBounds

section Helpers

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
private theorem sum_prism_layers (f : P I → ℝ) (b : Bool) :
    ∑ v : P I, f v = (∑ j : I, f (j, b)) + ∑ j : I, f (j, !b) := by
  rw [Fintype.sum_prod_type_right, Fintype.sum_bool]
  cases b
  · exact add_comm _ _
  · rfl

private theorem row_sum_eq
    (m : Finset (P I × P I) → ℝ) (d : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} (hS : S.card ≤ d) (u : I) :
    ∑ v : I, horiz m b S u v = m S + vertGap m b S u - diag m b S u := by
  have hF : feasible (m S) (fun p q => m (insert (p, q) S)) :=
    hfeas S [] (by simpa using hS)
  have hrow : ∑ w : P I, m (insert ((u, b), w) S) = 2 * m S := hF.row_sum (u, b)
  rw [sum_prism_layers (fun w => m (insert ((u, b), w) S)) b] at hrow
  have hother :
      m (insert (vertArc b u) S) + diag m b S u =
        ∑ j : I, m (insert ((u, b), (j, !b)) S) :=
    Finset.add_sum_erase Finset.univ (fun j => m (insert ((u, b), (j, !b)) S))
      (Finset.mem_univ u)
  rw [← hother] at hrow
  have h1 :
      ∑ v : I, horiz m b S u v =
        2 * m S - (m (insert (vertArc b u) S) + diag m b S u) :=
    eq_sub_of_add_eq hrow
  rw [h1, two_mul, vertGap, ← sub_sub, add_sub_assoc]

private theorem boundary_erase_erase
    (m : Finset (P I × P I) → ℝ) (b : Bool) (c : Finset (P I × P I))
    {R : Finset I} {u v : I} (hu : u ∈ R) (hv : v ∈ R.erase u) (i : I) :
    boundary m b c ((R.erase u).erase v) i =
      boundary m b c R i + horiz m b c i u + horiz m b c i v := by
  have hne : v ≠ u := (Finset.mem_erase.mp hv).1
  have hvR : v ∈ R := (Finset.mem_erase.mp hv).2
  have hcompl : ((R.erase u).erase v)ᶜ = insert v (insert u Rᶜ) := by
    ext w
    simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_insert]
    by_cases hwv : w = v <;> by_cases hwu : w = u <;> simp [hwv, hwu]
  have hvnot : v ∉ insert u Rᶜ := by
    simp [hne, hvR]
  have hunot : u ∉ Rᶜ := by
    simp [hu]
  unfold boundary
  rw [hcompl, Finset.sum_insert hvnot, Finset.sum_insert hunot]
  ring

private theorem sum_horiz_le_vertGap
    (m : Finset (P I × P I) → ℝ) (d : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {c : Finset (P I × P I)} (hc : c.card ≤ d) {S' : Finset I} {a b' : I}
    (hb' : b' ∉ S') (hfull : horiz m b c a b' = m c) :
    ∑ i ∈ S', horiz m b c i a ≤ vertGap m b c a := by
  have hF : feasible (m c) (fun p q => m (insert (p, q) c)) :=
    hfeas c [] (by simpa using hc)
  have hsub : S' ⊆ Finset.univ.erase b' := by
    intro i hi
    exact Finset.mem_erase.mpr ⟨fun heq => hb' (heq ▸ hi), Finset.mem_univ i⟩
  have hsymm : ∑ i ∈ S', horiz m b c i a = ∑ i ∈ S', horiz m b c a i :=
    Finset.sum_congr rfl fun i _ => hF.symm (i, b) (a, b)
  have hle : ∑ i ∈ S', horiz m b c a i ≤ ∑ i ∈ Finset.univ.erase b', horiz m b c a i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hF.nonneg_x (a, b) (i, b)
  have hsplit :
      horiz m b c a b' + ∑ i ∈ Finset.univ.erase b', horiz m b c a i =
        ∑ i : I, horiz m b c a i :=
    Finset.add_sum_erase Finset.univ (fun i => horiz m b c a i) (Finset.mem_univ b')
  have hrow : ∑ i : I, horiz m b c a i = m c + vertGap m b c a - diag m b c a :=
    row_sum_eq m d b hfeas hc a
  have hrem : ∑ i ∈ Finset.univ.erase b', horiz m b c a i = vertGap m b c a - diag m b c a := by
    rw [hfull, hrow, add_sub_assoc] at hsplit
    exact add_left_cancel hsplit
  have hdiag : 0 ≤ diag m b c a :=
    Finset.sum_nonneg fun j _ => hF.nonneg_x (a, b) (j, !b)
  rw [hsymm]
  exact le_trans hle (hrem ▸ sub_le_self _ hdiag)

private theorem mass_add_vertGap_eq
    (m : Finset (P I × P I) → ℝ) (d : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} (hS : S.card ≤ d) {R : Finset I} {u : I} (hu : u ∈ R) :
    m S + vertGap m b S u =
      boundary m b S R u + ∑ v ∈ R.erase u, m (horizChild b S u v) := by
  have hF : feasible (m S) (fun p q => m (insert (p, q) S)) :=
    hfeas S [] (by simpa using hS)
  have hrow := row_sum_eq m d b hfeas hS u
  have hpart :
      ∑ v : I, horiz m b S u v =
        (∑ v ∈ Rᶜ, horiz m b S u v) + ∑ v ∈ R.erase u, m (horizChild b S u v) := by
    have hcompl := Finset.sum_add_sum_compl R (fun v => horiz m b S u v)
    have herase := Finset.add_sum_erase R (fun v => horiz m b S u v) hu
    dsimp only at herase
    have hdiag0 : horiz m b S u u = 0 := hF.diag (u, b)
    rw [hdiag0, zero_add] at herase
    rw [← hcompl, ← herase, add_comm]
    rfl
  unfold boundary
  linarith

private theorem boundary_child_le
    (m : Finset (P I × P I) → ℝ) (d : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} (hS : S.card + 1 ≤ d) (R : Finset I) (u v i : I) :
    boundary m b (horizChild b S u v) R i ≤ boundary m b S R i := by
  have hstep : ∀ e : P I × P I, m (insert e (horizChild b S u v)) ≤ m (insert e S) := by
    intro e
    have he : (insert e S).card ≤ d := le_trans (Finset.card_insert_le e S) hS
    have hF := hfeas (insert e S) [] (by simpa using he)
    dsimp only [horizChild]
    rw [Finset.insert_comm]
    exact hF.le_q (u, b) (v, b)
  unfold boundary diag horiz
  exact add_le_add
    (Finset.sum_le_sum fun j _ => hstep (diagArc b i j))
    (Finset.sum_le_sum fun w _ => hstep (horizArc b i w))

private theorem sum_child_insert_le
    (m : Finset (P I × P I) → ℝ) (d : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} (hS : S.card + 1 ≤ d)
    (u : I) (A : Finset I) (e : P I × P I) :
    ∑ v ∈ A, m (insert e (horizChild b S u v)) ≤
      m (insert e S) + eval m (insert e S) [vertArc b u] := by
  set T : Finset (P I × P I) := insert e S
  have hT : T.card ≤ d := le_trans (Finset.card_insert_le e S) hS
  have hF : feasible (m T) (fun p q => m (insert (p, q) T)) :=
    hfeas T [] (by simpa using hT)
  have hcongr : ∑ v ∈ A, m (insert e (horizChild b S u v)) = ∑ v ∈ A, horiz m b T u v := by
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [horizChild, horiz, T]
    rw [Finset.insert_comm]
  have hsub : ∑ v ∈ A, horiz m b T u v ≤ ∑ v : I, horiz m b T u v :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      fun v _ _ => hF.nonneg_x (u, b) (v, b)
  have hdiag : 0 ≤ diag m b T u :=
    Finset.sum_nonneg fun j _ => hF.nonneg_x (u, b) (j, !b)
  have hrow := row_sum_eq m d b hfeas hT u
  have heval : eval m T [vertArc b u] = vertGap m b T u := by
    simp [eval, vertGap]
  rw [hcongr, heval]
  linarith

private theorem sum_child_boundary_le
    (m : Finset (P I × P I) → ℝ) (d : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} (hS : S.card + 1 ≤ d)
    (R : Finset I) (u : I) (A : Finset I) (i : I) :
    ∑ v ∈ A, boundary m b (horizChild b S u v) R i ≤
      boundary m b S R i + boundaryVertGap m b S R i u := by
  have hd :
      ∑ v ∈ A, diag m b (horizChild b S u v) i ≤
        diag m b S i +
          ∑ j ∈ Finset.univ.erase i, eval m (insert (diagArc b i j) S) [vertArc b u] := by
    unfold diag
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ =>
      sum_child_insert_le m d b hfeas hS u A (diagArc b i j)
  have hh :
      ∑ v ∈ A, ∑ w ∈ Rᶜ, horiz m b (horizChild b S u v) i w ≤
        (∑ w ∈ Rᶜ, horiz m b S i w) +
          ∑ w ∈ Rᶜ, eval m (insert (horizArc b i w) S) [vertArc b u] := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun w _ =>
      sum_child_insert_le m d b hfeas hS u A (horizArc b i w)
  unfold boundary boundaryVertGap
  rw [Finset.sum_add_distrib]
  linarith

private theorem sum_child_vertGap_le
    (m : Finset (P I × P I) → ℝ) (d : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} (hS : S.card + 1 ≤ d)
    {R : Finset I} {u : I} (hu : u ∈ R) (i : I) :
    ∑ v ∈ R.erase u, vertGap m b (horizChild b S u v) i ≤
      vertGap m b S i + vertGap m b S u - boundaryVertGap m b S R u i := by
  have hFi := hfeas S [vertArc b i] (by simpa using hS)
  have hFu := hfeas S [vertArc b u] (by simpa using hS)
  have hrow :
      ∑ w : P I, eval m (insert ((u, b), w) S) [vertArc b i] = 2 * eval m S [vertArc b i] :=
    hFi.row_sum (u, b)
  rw [sum_prism_layers (fun w => eval m (insert ((u, b), w) S) [vertArc b i]) b] at hrow
  have hsame :
      ∑ v : I, eval m (insert ((u, b), (v, b)) S) [vertArc b i] =
        (∑ v ∈ R.erase u, vertGap m b (horizChild b S u v) i) +
          ∑ w ∈ Rᶜ, eval m (insert (horizArc b u w) S) [vertArc b i] := by
    have hcompl := Finset.sum_add_sum_compl R
      (fun v => eval m (insert ((u, b), (v, b)) S) [vertArc b i])
    have herase := Finset.add_sum_erase R
      (fun v => eval m (insert ((u, b), (v, b)) S) [vertArc b i]) hu
    dsimp only at herase
    have hdiag0 : eval m (insert ((u, b), (u, b)) S) [vertArc b i] = 0 := hFi.diag (u, b)
    rw [hdiag0, zero_add] at herase
    rw [← hcompl, ← herase]
    rfl
  have hother :
      ∑ j : I, eval m (insert ((u, b), (j, !b)) S) [vertArc b i] =
        eval m (insert (vertArc b u) S) [vertArc b i] +
          ∑ j ∈ Finset.univ.erase u, eval m (insert (diagArc b u j) S) [vertArc b i] :=
    (Finset.add_sum_erase Finset.univ
      (fun j => eval m (insert ((u, b), (j, !b)) S) [vertArc b i]) (Finset.mem_univ u)).symm
  have hsymm_gap :
      vertGap m b S i - eval m (insert (vertArc b u) S) [vertArc b i] =
        vertGap m b S u - eval m (insert (vertArc b i) S) [vertArc b u] := by
    simp only [eval, vertGap]
    rw [Finset.insert_comm (vertArc b i) (vertArc b u) S]
    ring
  have hnonneg : 0 ≤ eval m (insert (vertArc b i) S) [vertArc b u] :=
    hFu.nonneg_x (i, b) (i, !b)
  have heval_i : eval m S [vertArc b i] = vertGap m b S i := by
    simp [eval, vertGap]
  rw [hsame, hother, heval_i] at hrow
  unfold boundaryVertGap
  linarith

private theorem sum_child_vertGap_self_le
    (m : Finset (P I × P I) → ℝ) (d : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} (hS : S.card + 1 ≤ d)
    (A : Finset I) (u : I) :
    ∑ v ∈ A, vertGap m b (horizChild b S u v) u ≤ 2 * vertGap m b S u := by
  have hFu := hfeas S [vertArc b u] (by simpa using hS)
  have hrow := hFu.row_sum (u, b)
  rw [sum_prism_layers (fun w => eval m (insert ((u, b), w) S) [vertArc b u]) b] at hrow
  have hother : 0 ≤ ∑ j : I, eval m (insert ((u, b), (j, !b)) S) [vertArc b u] :=
    Finset.sum_nonneg fun j _ => hFu.nonneg_x (u, b) (j, !b)
  have hsub :
      ∑ v ∈ A, vertGap m b (horizChild b S u v) u ≤
        ∑ v : I, eval m (insert ((u, b), (v, b)) S) [vertArc b u] := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) ?_
    intro v _ _
    exact hFu.nonneg_x (u, b) (v, b)
  have heval_u : eval m S [vertArc b u] = vertGap m b S u := by
    simp [eval, vertGap]
  rw [heval_u] at hrow
  linarith

private theorem vertGap_horizChild_symm
    (m : Finset (P I × P I) → ℝ) (d : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} (hS : S.card + 1 ≤ d) (u i : I) :
    vertGap m b (horizChild b S u i) i = vertGap m b (horizChild b S i u) i := by
  have hFi := hfeas S [vertArc b i] (by simpa using hS)
  simpa [eval, vertGap, horizChild, horizArc] using hFi.symm (u, b) (i, b)

private theorem boundaryVertGap_nonneg
    (m : Finset (P I × P I) → ℝ) (d : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {S : Finset (P I × P I)} (hS : S.card + 1 ≤ d) (R : Finset I) (i u : I) :
    0 ≤ boundaryVertGap m b S R i u := by
  have hFu := hfeas S [vertArc b u] (by simpa using hS)
  unfold boundaryVertGap
  exact add_nonneg
    (Finset.sum_nonneg fun j _ => hFu.nonneg_x (i, b) (j, !b))
    (Finset.sum_nonneg fun w _ => hFu.nonneg_x (i, b) (w, b))

omit [Fintype I] in
private theorem sum_offdiag_swap (R : Finset I) (F : I → I → ℝ) :
    ∑ u ∈ R, ∑ i ∈ R.erase u, F u i = ∑ u ∈ R, ∑ i ∈ R.erase u, F i u := by
  have h1 : ∀ u ∈ R, ∑ i ∈ R.erase u, F u i = ∑ i ∈ R, if i ≠ u then F u i else 0 := by
    intro u _
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simp [Finset.mem_erase, and_comm]
  have h2 : ∀ u ∈ R, ∑ i ∈ R.erase u, F i u = ∑ i ∈ R, if i ≠ u then F i u else 0 := by
    intro u _
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simp [Finset.mem_erase, and_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases h : u = i <;> simp [h, eq_comm]

private theorem mass_le_sum_zero
    (m : Finset (P I × P I) → ℝ) (d : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {R : Finset I} {S : Finset (P I × P I)} (hS : S.card ≤ d) (hcard : R.card = 1) :
    m S ≤ ∑ i ∈ R, (priceCoeff 0 * vertGap m b S i + boundary m b S R i) := by
  rcases Finset.card_eq_one.mp hcard with ⟨u, rfl⟩
  have hF := hfeas S [] (by simpa using hS)
  have hvg : 0 ≤ vertGap m b S u := sub_nonneg.mpr (hF.le_q (u, b) (u, !b))
  have hsplit := mass_add_vertGap_eq m d b hfeas hS (Finset.mem_singleton_self u)
  simp only [Finset.erase_singleton, Finset.sum_empty, add_zero] at hsplit
  rw [Finset.sum_singleton, priceCoeff_zero, zero_mul, zero_add]
  linarith

private theorem mass_le_sum_one
    (m : Finset (P I × P I) → ℝ) (d : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    {R : Finset I} {S : Finset (P I × P I)} (hS : S.card + 1 ≤ d) (hcard : R.card = 3) :
    m S ≤ ∑ i ∈ R, (priceCoeff 1 * vertGap m b S i + boundary m b S R i) := by
  have hneR : R.Nonempty := Finset.card_pos.mp (by omega)
  rcases hneR with ⟨u, hu⟩
  set A : Finset I := R.erase u
  have hAcard : A.card = 2 := by
    rw [Finset.card_erase_of_mem hu, hcard]
  have hchild : ∀ v ∈ A,
      m (horizChild b S u v) ≤
        (∑ i ∈ A.erase v, boundary m b S R i) +
          vertGap m b (horizChild b S u v) u + vertGap m b S v := by
    intro v hv
    set c := horizChild b S u v
    set R' := A.erase v
    have hne : v ≠ u := (Finset.mem_erase.mp hv).1
    have hc : c.card ≤ d := le_trans (Finset.card_insert_le (horizArc b u v) S) hS
    have hR'card : R'.card = 1 := by
      rw [Finset.card_erase_of_mem hv, hAcard]
    have hbase := mass_le_sum_zero m d b hfeas hc hR'card
    simp only [priceCoeff_zero, zero_mul, zero_add] at hbase
    have hexpand :
        ∑ i ∈ R', boundary m b c R' i =
          (∑ i ∈ R', boundary m b c R i) +
            (∑ i ∈ R', horiz m b c i u) + ∑ i ∈ R', horiz m b c i v := by
      rw [Finset.sum_congr rfl fun i _ => boundary_erase_erase m b c hu hv i]
      simp only [Finset.sum_add_distrib]
    have hbnd : ∑ i ∈ R', boundary m b c R i ≤ ∑ i ∈ R', boundary m b S R i :=
      Finset.sum_le_sum fun i _ => boundary_child_le m d b hfeas hS R u v i
    have hvnot : v ∉ R' := Finset.not_mem_erase v A
    have hunot : u ∉ R' := fun hmem => Finset.not_mem_erase u R (Finset.mem_of_mem_erase hmem)
    have hfull_uv : horiz m b c u v = m c := by
      dsimp only [c, horiz, horizChild]
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_self (horizArc b u v) S)]
    have hF_c := hfeas c [] (by simpa using hc)
    have hfull_vu : horiz m b c v u = m c :=
      (hF_c.symm (v, b) (u, b)).trans hfull_uv
    have hsum_u : ∑ i ∈ R', horiz m b c i u ≤ vertGap m b c u :=
      sum_horiz_le_vertGap m d b hfeas hc hvnot hfull_uv
    have hsum_v : ∑ i ∈ R', horiz m b c i v ≤ vertGap m b S v := by
      have h1 : ∑ i ∈ R', horiz m b c i v ≤ vertGap m b c v :=
        sum_horiz_le_vertGap m d b hfeas hc hunot hfull_vu
      have hFv := hfeas S [vertArc b v] (by simpa using hS)
      have h2 : vertGap m b c v ≤ vertGap m b S v := by
        simpa [eval, vertGap, c, horizChild, horizArc] using hFv.le_q (u, b) (v, b)
      exact le_trans h1 h2
    linarith
  have hsum_bnd :
      ∑ v ∈ A, ∑ i ∈ A.erase v, boundary m b S R i = ∑ i ∈ A, boundary m b S R i := by
    rw [sum_offdiag_swap A (fun _ i => boundary m b S R i)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hcard_er : (A.erase i).card = 1 := by
      rw [Finset.card_erase_of_mem hi, hAcard]
    simp [hcard_er]
  have hsum_children :
      ∑ v ∈ A, m (horizChild b S u v) ≤
        (∑ i ∈ A, boundary m b S R i) + 2 * vertGap m b S u + ∑ v ∈ A, vertGap m b S v := by
    have h1 := Finset.sum_le_sum fun v hv => hchild v hv
    simp only [Finset.sum_add_distrib] at h1
    have h2 := sum_child_vertGap_self_le m d b hfeas hS A u
    linarith
  have hsplit := mass_add_vertGap_eq m d b hfeas (S := S) (by omega) hu
  have hsumR_bnd :
      boundary m b S R u + ∑ i ∈ A, boundary m b S R i = ∑ i ∈ R, boundary m b S R i :=
    Finset.add_sum_erase R (fun i => boundary m b S R i) hu
  have hsumR_vg :
      vertGap m b S u + ∑ i ∈ A, vertGap m b S i = ∑ i ∈ R, vertGap m b S i :=
    Finset.add_sum_erase R (fun i => vertGap m b S i) hu
  simp only [priceCoeff_one, one_mul, Finset.sum_add_distrib]
  linarith

private theorem mass_le_sum_step
    (m : Finset (P I × P I) → ℝ) (d : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    (k : ℕ) (hk : 1 ≤ k)
    (ih : ∀ (R' : Finset I) (c : Finset (P I × P I)),
      c.card + k ≤ d → R'.card = 2 * k + 1 →
      m c ≤ ∑ i ∈ R', (priceCoeff k * vertGap m b c i + boundary m b c R' i))
    {R : Finset I} {S : Finset (P I × P I)}
    (hS : S.card + (k + 1) ≤ d) (hcard : R.card = 2 * (k + 1) + 1) :
    m S ≤ ∑ i ∈ R, (priceCoeff (k + 1) * vertGap m b S i + boundary m b S R i) := by
  set a : ℝ := priceCoeff k
  have ha1 : (1 : ℝ) ≤ a := priceCoeff_ge_one hk
  have ha0 : (0 : ℝ) ≤ a := le_trans zero_le_one ha1
  have hS1 : S.card + 1 ≤ d := by omega
  have hpivot : ∀ u ∈ R,
      m S + vertGap m b S u ≤
        (∑ i ∈ R, boundary m b S R i) +
          a * (∑ i ∈ R.erase u, (vertGap m b S i + vertGap m b S u)) +
          (∑ v ∈ R.erase u, vertGap m b (horizChild b S u v) u) -
          (a - 1) * (∑ i ∈ R.erase u, vertGap m b (horizChild b S u i) i) +
          (∑ i ∈ R.erase u, boundaryVertGap m b S R i u) -
          a * (∑ i ∈ R.erase u, boundaryVertGap m b S R u i) := by
    intro u hu
    set A : Finset I := R.erase u
    have hchild : ∀ v ∈ A,
        m (horizChild b S u v) ≤
          vertGap m b (horizChild b S u v) u +
            vertGap m b (horizChild b S u v) v +
            (∑ i ∈ A.erase v, a * vertGap m b (horizChild b S u v) i) +
            ∑ i ∈ A.erase v, boundary m b (horizChild b S u v) R i := by
      intro v hv
      set c := horizChild b S u v
      set R' := A.erase v
      have hc_ok : c.card + k ≤ d := by
        have hle := Finset.card_insert_le (horizArc b u v) S
        dsimp only [c, horizChild]
        omega
      have hc : c.card ≤ d := by omega
      have hR'card : R'.card = 2 * k + 1 := by
        rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hu, hcard]
        omega
      have hih := ih R' c hc_ok hR'card
      have hexpand :
          ∑ i ∈ R', (a * vertGap m b c i + boundary m b c R' i) =
            (∑ i ∈ R', a * vertGap m b c i) +
              (∑ i ∈ R', boundary m b c R i) +
              (∑ i ∈ R', horiz m b c i u) + ∑ i ∈ R', horiz m b c i v := by
        rw [Finset.sum_congr rfl fun i _ => by
          rw [boundary_erase_erase m b c hu hv i]]
        simp only [Finset.sum_add_distrib]
        ring
      have hvnot : v ∉ R' := Finset.not_mem_erase v A
      have hunot : u ∉ R' := fun hmem => Finset.not_mem_erase u R (Finset.mem_of_mem_erase hmem)
      have hfull_uv : horiz m b c u v = m c := by
        dsimp only [c, horiz, horizChild]
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_self (horizArc b u v) S)]
      have hF_c := hfeas c [] (by simpa using hc)
      have hfull_vu : horiz m b c v u = m c :=
        (hF_c.symm (v, b) (u, b)).trans hfull_uv
      have hsum_u : ∑ i ∈ R', horiz m b c i u ≤ vertGap m b c u :=
        sum_horiz_le_vertGap m d b hfeas hc hvnot hfull_uv
      have hsum_v : ∑ i ∈ R', horiz m b c i v ≤ vertGap m b c v :=
        sum_horiz_le_vertGap m d b hfeas hc hunot hfull_vu
      linarith
    have hsum_children :
        ∑ v ∈ A, m (horizChild b S u v) ≤
          (∑ v ∈ A, vertGap m b (horizChild b S u v) u) +
            (∑ i ∈ A, (vertGap m b (horizChild b S u i) i +
              a * ∑ v ∈ A.erase i, vertGap m b (horizChild b S u v) i)) +
            ∑ i ∈ A, ∑ v ∈ A.erase i, boundary m b (horizChild b S u v) R i := by
      have h1 := Finset.sum_le_sum fun v hv => hchild v hv
      simp only [Finset.sum_add_distrib] at h1
      have hswap_vg :
          ∑ v ∈ A, ∑ i ∈ A.erase v, a * vertGap m b (horizChild b S u v) i =
            ∑ i ∈ A, a * ∑ v ∈ A.erase i, vertGap m b (horizChild b S u v) i := by
        rw [sum_offdiag_swap A (fun v i => a * vertGap m b (horizChild b S u v) i)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
      have hswap_bnd :
          ∑ v ∈ A, ∑ i ∈ A.erase v, boundary m b (horizChild b S u v) R i =
            ∑ i ∈ A, ∑ v ∈ A.erase i, boundary m b (horizChild b S u v) R i :=
        sum_offdiag_swap A (fun v i => boundary m b (horizChild b S u v) R i)
      rw [hswap_vg, hswap_bnd] at h1
      simp only [Finset.sum_add_distrib]
      linarith
    have hvg_part :
        ∑ i ∈ A, (vertGap m b (horizChild b S u i) i +
            a * ∑ v ∈ A.erase i, vertGap m b (horizChild b S u v) i) ≤
          a * (∑ i ∈ A, (vertGap m b S i + vertGap m b S u)) -
            a * (∑ i ∈ A, boundaryVertGap m b S R u i) -
            (a - 1) * (∑ i ∈ A, vertGap m b (horizChild b S u i) i) := by
      have hterm : ∀ i ∈ A,
          vertGap m b (horizChild b S u i) i +
              a * ∑ v ∈ A.erase i, vertGap m b (horizChild b S u v) i ≤
            a * (vertGap m b S i + vertGap m b S u) -
              a * boundaryVertGap m b S R u i -
              (a - 1) * vertGap m b (horizChild b S u i) i := by
        intro i hi
        have herase :
            vertGap m b (horizChild b S u i) i +
                ∑ v ∈ A.erase i, vertGap m b (horizChild b S u v) i =
              ∑ v ∈ A, vertGap m b (horizChild b S u v) i :=
          Finset.add_sum_erase A (fun v => vertGap m b (horizChild b S u v) i) hi
        have hle := sum_child_vertGap_le m d b hfeas hS1 hu i
        have hmul :
            a * (∑ v ∈ A, vertGap m b (horizChild b S u v) i) ≤
              a * (vertGap m b S i + vertGap m b S u - boundaryVertGap m b S R u i) :=
          mul_le_mul_of_nonneg_left hle ha0
        have hexp :
            a * (∑ v ∈ A, vertGap m b (horizChild b S u v) i) =
              a * vertGap m b (horizChild b S u i) i +
                a * ∑ v ∈ A.erase i, vertGap m b (horizChild b S u v) i := by
          rw [← herase, mul_add]
        have hsub :
            a * (vertGap m b S i + vertGap m b S u - boundaryVertGap m b S R u i) =
              a * (vertGap m b S i + vertGap m b S u) - a * boundaryVertGap m b S R u i :=
          mul_sub _ _ _
        have hself :
            (a - 1) * vertGap m b (horizChild b S u i) i =
              a * vertGap m b (horizChild b S u i) i - vertGap m b (horizChild b S u i) i := by
          ring
        linarith
      have hsum := Finset.sum_le_sum hterm
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
      exact hsum
    have hbnd_part :
        ∑ i ∈ A, ∑ v ∈ A.erase i, boundary m b (horizChild b S u v) R i ≤
          (∑ i ∈ A, boundary m b S R i) + ∑ i ∈ A, boundaryVertGap m b S R i u := by
      have hterm : ∀ i ∈ A,
          ∑ v ∈ A.erase i, boundary m b (horizChild b S u v) R i ≤
            boundary m b S R i + boundaryVertGap m b S R i u := fun i _ =>
        sum_child_boundary_le m d b hfeas hS1 R u (A.erase i) i
      have hsum := Finset.sum_le_sum hterm
      simpa [Finset.sum_add_distrib] using hsum
    have hsplit := mass_add_vertGap_eq m d b hfeas (S := S) (by omega) hu
    have hsumR_bnd :
        boundary m b S R u + ∑ i ∈ A, boundary m b S R i = ∑ i ∈ R, boundary m b S R i :=
      Finset.add_sum_erase R (fun i => boundary m b S R i) hu
    linarith
  have havg := Finset.sum_le_sum hpivot
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at havg
  have hcardR : (R.card : ℝ) = 2 * (k : ℝ) + 3 := by
    have hnat : R.card = 2 * k + 3 := by omega
    rw [hnat]
    push_cast
    ring
  have hsum_mass : ∑ _u ∈ R, m S = (2 * (k : ℝ) + 3) * m S := by
    rw [Finset.sum_const, nsmul_eq_mul, hcardR]
  have hsum_bnd :
      ∑ _u ∈ R, ∑ i ∈ R, boundary m b S R i =
        (2 * (k : ℝ) + 3) * ∑ i ∈ R, boundary m b S R i := by
    rw [Finset.sum_const, nsmul_eq_mul, hcardR]
  have hpart1 :
      ∑ u ∈ R, ∑ _i ∈ R.erase u, vertGap m b S u =
        (2 * (k : ℝ) + 2) * ∑ u ∈ R, vertGap m b S u := by
    have hinner : ∀ u ∈ R,
        ∑ _i ∈ R.erase u, vertGap m b S u = (2 * (k : ℝ) + 2) * vertGap m b S u := by
      intro u hu
      have hcer : ((R.erase u).card : ℝ) = 2 * (k : ℝ) + 2 := by
        rw [Finset.card_erase_of_mem hu]
        have hnat : R.card - 1 = 2 * k + 2 := by omega
        rw [hnat]
        push_cast
        ring
      rw [Finset.sum_const, nsmul_eq_mul, hcer]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  have hpart2 :
      ∑ u ∈ R, ∑ i ∈ R.erase u, vertGap m b S i =
        (2 * (k : ℝ) + 2) * ∑ u ∈ R, vertGap m b S u := by
    rw [sum_offdiag_swap R (fun _ i => vertGap m b S i)]
    exact hpart1
  have hsum_self_symm :
      ∑ u ∈ R, ∑ i ∈ R.erase u, vertGap m b (horizChild b S u i) i =
        ∑ u ∈ R, ∑ v ∈ R.erase u, vertGap m b (horizChild b S u v) u := by
    rw [sum_offdiag_swap R (fun u i => vertGap m b (horizChild b S u i) i)]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    exact vertGap_horizChild_symm m d b hfeas hS1 v u
  have hsum_self_nonneg :
      0 ≤ ∑ u ∈ R, ∑ v ∈ R.erase u, vertGap m b (horizChild b S u v) u := by
    refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_
    have hFu := hfeas S [vertArc b u] (by simpa using hS1)
    simpa [eval, vertGap, horizChild, horizArc] using hFu.nonneg_x (u, b) (v, b)
  have hsum_self_le :
      ∑ u ∈ R, ∑ v ∈ R.erase u, vertGap m b (horizChild b S u v) u ≤
        2 * ∑ u ∈ R, vertGap m b S u := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ => sum_child_vertGap_self_le m d b hfeas hS1 (R.erase u) u
  have hself_term :
      (2 - a) * (∑ u ∈ R, ∑ v ∈ R.erase u, vertGap m b (horizChild b S u v) u) ≤
        2 * max (2 - a) 0 * ∑ u ∈ R, vertGap m b S u := by
    have h1 :
        (2 - a) * (∑ u ∈ R, ∑ v ∈ R.erase u, vertGap m b (horizChild b S u v) u) ≤
          max (2 - a) 0 * (∑ u ∈ R, ∑ v ∈ R.erase u, vertGap m b (horizChild b S u v) u) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hsum_self_nonneg
    have h2 :
        max (2 - a) 0 * (∑ u ∈ R, ∑ v ∈ R.erase u, vertGap m b (horizChild b S u v) u) ≤
          max (2 - a) 0 * (2 * ∑ u ∈ R, vertGap m b S u) :=
      mul_le_mul_of_nonneg_left hsum_self_le (le_max_right _ _)
    linarith
  have hsum_bvg_swap :
      ∑ u ∈ R, ∑ i ∈ R.erase u, boundaryVertGap m b S R i u =
        ∑ u ∈ R, ∑ i ∈ R.erase u, boundaryVertGap m b S R u i :=
    sum_offdiag_swap R (fun u i => boundaryVertGap m b S R i u)
  have hsum_bvg_nonneg :
      0 ≤ ∑ u ∈ R, ∑ i ∈ R.erase u, boundaryVertGap m b S R u i :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun i _ =>
      boundaryVertGap_nonneg m d b hfeas hS1 R u i
  have hbvg_cancel :
      (∑ u ∈ R, ∑ i ∈ R.erase u, boundaryVertGap m b S R i u) -
          a * (∑ u ∈ R, ∑ i ∈ R.erase u, boundaryVertGap m b S R u i) ≤ 0 := by
    rw [hsum_bvg_swap]
    nlinarith
  rw [hsum_mass, hsum_bnd, hpart1, hpart2, hsum_self_symm] at havg
  have hcomb :
      (2 * (k : ℝ) + 3) * m S ≤
        ((4 * (k : ℝ) + 4) * a + 2 * max (2 - a) 0 - 1) * (∑ i ∈ R, vertGap m b S i) +
          (2 * (k : ℝ) + 3) * ∑ i ∈ R, boundary m b S R i := by
    nlinarith
  have hden : (0 : ℝ) < 2 * (k : ℝ) + 3 := by positivity
  have hdiv :
      m S ≤
        (((4 * (k : ℝ) + 4) * a + 2 * max (2 - a) 0 - 1) / (2 * (k : ℝ) + 3)) *
          (∑ i ∈ R, vertGap m b S i) +
          ∑ i ∈ R, boundary m b S R i := by
    rw [← mul_le_mul_left hden]
    have hden_ne : (2 * (k : ℝ) + 3) ≠ 0 := ne_of_gt hden
    calc (2 * (k : ℝ) + 3) * m S
        ≤ ((4 * (k : ℝ) + 4) * a + 2 * max (2 - a) 0 - 1) * (∑ i ∈ R, vertGap m b S i) +
            (2 * (k : ℝ) + 3) * ∑ i ∈ R, boundary m b S R i := hcomb
      _ = (2 * (k : ℝ) + 3) *
            ((((4 * (k : ℝ) + 4) * a + 2 * max (2 - a) 0 - 1) / (2 * (k : ℝ) + 3)) *
              (∑ i ∈ R, vertGap m b S i) +
              ∑ i ∈ R, boundary m b S R i) := by
          field_simp [hden_ne]
          ring
  simpa only [priceCoeff, a, Finset.sum_add_distrib, ← Finset.mul_sum] using hdiv

end Helpers

section Main

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- On an odd subset `R`, `m S` is less than or equal to the weighted vertical gaps plus the boundary sum. -/
theorem mass_le_sum_sharp
    (m : Finset (P I × P I) → ℝ) (d : ℕ) (b : Bool)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    (k : ℕ) (R : Finset I) (S : Finset (P I × P I))
    (hS : S.card + k ≤ d) (hcard : R.card = 2 * k + 1) :
    m S ≤ ∑ i ∈ R, (priceCoeff k * vertGap m b S i + boundary m b S R i) := by
  induction k generalizing R S with
  | zero =>
    exact mass_le_sum_zero m d b hfeas (by omega) (by simpa using hcard)
  | succ k ih =>
    cases k with
    | zero =>
      exact mass_le_sum_one m d b hfeas hS (by simpa using hcard)
    | succ k' =>
      exact mass_le_sum_step m d b hfeas (k' + 1) (Nat.succ_le_succ (Nat.zero_le k'))
        (fun R' c hc hR' => ih R' c hc hR') hS hcard

/-- On an odd prism at signed budget `d`, `priceCoeff d * vertGapSum + diagSum` is `1` or more. -/
theorem sharp_defect_ge_one
    (m : Finset (P I × P I) → ℝ) (d : ℕ)
    (hcard : Fintype.card I = 2 * d + 1)
    (hm0 : m ∅ = 1)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N)) :
    (1 : ℝ) ≤ priceCoeff d * vertGapSum (baseProj m) + diagSum (baseProj m) := by
  have hmain := mass_le_sum_sharp m d true hfeas d Finset.univ ∅
    (by simp) (by simpa [Finset.card_univ] using hcard)
  simpa [hm0, vertGap, boundary, diag, vertArc, diagArc, vertGapSum, diagSum, baseProj,
    Finset.sum_add_distrib, ← Finset.mul_sum] using hmain

/-- For `1 ≤ d`, `2 ^ (d - 1) * vertGapSum + diagSum` is `1` or more at signed budget `d`. -/
theorem sharp_defect_two_pow_ge_one
    (m : Finset (P I × P I) → ℝ) (d : ℕ) (hd : 1 ≤ d)
    (hcard : Fintype.card I = 2 * d + 1)
    (hm0 : m ∅ = 1)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N)) :
    (1 : ℝ) ≤ (2 : ℝ) ^ (d - 1) * vertGapSum (baseProj m) + diagSum (baseProj m) := by
  have hx : feasible 1 (baseProj m) := by
    simpa [eval, baseProj, hm0] using hfeas ∅ [] (by simp)
  have hA : 0 ≤ vertGapSum (baseProj m) := vertGapSum_nonneg (baseProj m) hx
  have h1 := sharp_defect_ge_one m d hcard hm0 hfeas
  have h2 := mul_le_mul_of_nonneg_right (priceCoeff_le_two_pow hd) hA
  linarith

/-- At signed budget `d`, the factorial coefficient obeys the deficiency bound. -/
theorem sharp_defect_factorial_ge_one
    (m : Finset (P I × P I) → ℝ) (d : ℕ)
    (hcard : Fintype.card I = 2 * d + 1)
    (hm0 : m ∅ = 1)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N)) :
    (1 : ℝ) ≤
      ((8 : ℝ) ^ d * (Nat.factorial d : ℝ) ^ 2 / (Nat.factorial (2 * d + 1) : ℝ)) *
        vertGapSum (baseProj m) + diagSum (baseProj m) := by
  have hx : feasible 1 (baseProj m) := by
    simpa [eval, baseProj, hm0] using hfeas ∅ [] (by simp)
  have hA : 0 ≤ vertGapSum (baseProj m) := vertGapSum_nonneg (baseProj m) hx
  have h1 := sharp_defect_ge_one m d hcard hm0 hfeas
  have h2 := mul_le_mul_of_nonneg_right (priceCoeff_le_factorial d) hA
  linarith

/-- For `d ≤ 2`, `2 * vertGapSum + diagSum` is `1` or more at signed budget `d`. -/
theorem sharp_defect_le_two
    (m : Finset (P I × P I) → ℝ) (d : ℕ) (hd : d ≤ 2)
    (hcard : Fintype.card I = 2 * d + 1)
    (hm0 : m ∅ = 1)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N)) :
    (1 : ℝ) ≤ 2 * vertGapSum (baseProj m) + diagSum (baseProj m) := by
  have hx : feasible 1 (baseProj m) := by
    simpa [eval, baseProj, hm0] using hfeas ∅ [] (by simp)
  have hA : 0 ≤ vertGapSum (baseProj m) := vertGapSum_nonneg (baseProj m) hx
  have h1 := sharp_defect_ge_one m d hcard hm0 hfeas
  have h2 := mul_le_mul_of_nonneg_right (priceCoeff_le_two_of_le_two hd) hA
  linarith

/-- On an odd prism, each signed feasible lift of budget `d` obeys the cost bound. -/
theorem cost_ge
    (m : Finset (P I × P I) → ℝ) (d : ℕ) (α β : ℝ)
    (hcard : Fintype.card I = 2 * d + 1)
    (hm0 : m ∅ = 1)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N))
    (hα : 0 ≤ α) (hαβ : (priceCoeff d + 1) * α ≤ β) :
    (α + β) * (Fintype.card I : ℝ) + α ≤
      (1 / 2 : ℝ) * ∑ u : P I, ∑ v : P I,
        ((if u.2 = v.2 then 0 else α) + (if u.1 = v.1 then 0 else β)) * baseProj m u v := by
  have hx : feasible 1 (baseProj m) := by
    simpa [eval, baseProj, hm0] using hfeas ∅ [] (by simp)
  have hdef := sharp_defect_ge_one m d hcard hm0 hfeas
  have hA : 0 ≤ vertGapSum (baseProj m) := vertGapSum_nonneg (baseProj m) hx
  have hα_mul : α ≤ α * (priceCoeff d * vertGapSum (baseProj m) + diagSum (baseProj m)) := by
    simpa [mul_one] using mul_le_mul_of_nonneg_left hdef hα
  have hgap : 0 ≤ (β - (priceCoeff d + 1) * α) * vertGapSum (baseProj m) :=
    mul_nonneg (sub_nonneg.mpr hαβ) hA
  rw [cost_eq α β (baseProj m) hx]
  linarith

/-- For `d ≤ 2`, each signed feasible lift of budget `d` has a cost of `4 * Fintype.card I + 1` or more. -/
theorem objective_ge_of_le_two
    (m : Finset (P I × P I) → ℝ) (d : ℕ) (hd : d ≤ 2)
    (hcard : Fintype.card I = 2 * d + 1)
    (hm0 : m ∅ = 1)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N)) :
    4 * (Fintype.card I : ℝ) + 1 ≤
      (1 / 2 : ℝ) * ∑ u : P I, ∑ v : P I,
        ((if u.2 = v.2 then 0 else 1 : ℝ) + 3 * (if u.1 = v.1 then 0 else 1 : ℝ)) * m {(u, v)} := by
  have hαβ : (priceCoeff d + 1) * (1 : ℝ) ≤ 3 := by
    have h2 := priceCoeff_le_two_of_le_two hd
    linarith
  have hmain := cost_ge m d 1 3 hcard hm0 hfeas zero_le_one hαβ
  have h4 : (1 : ℝ) + 3 = 4 := by norm_num
  have hcongr :
      ∑ u : P I, ∑ v : P I,
        ((if u.2 = v.2 then 0 else (1 : ℝ)) + (if u.1 = v.1 then 0 else (3 : ℝ))) * baseProj m u v =
      ∑ u : P I, ∑ v : P I,
        ((if u.2 = v.2 then 0 else 1 : ℝ) + 3 * (if u.1 = v.1 then 0 else 1 : ℝ)) * m {(u, v)} := by
    refine Finset.sum_congr rfl fun u _ => ?_
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h1 : u.1 = v.1 <;> simp [h1, baseProj]
  rw [h4, hcongr] at hmain
  exact hmain

/-- For each `d`, the prism cost with column weight `priceCoeff d + 1` is `(priceCoeff d + 2) * Fintype.card I + 1` or more. -/
theorem objective_ge
    (m : Finset (P I × P I) → ℝ) (d : ℕ)
    (hcard : Fintype.card I = 2 * d + 1)
    (hm0 : m ∅ = 1)
    (hfeas : ∀ (S : Finset (P I × P I)) (N : List (P I × P I)),
      S.card + N.length ≤ d →
      feasible (eval m S N) (fun u v => eval m (insert (u, v) S) N)) :
    (priceCoeff d + 2) * (Fintype.card I : ℝ) + 1 ≤
      (1 / 2 : ℝ) * ∑ u : P I, ∑ v : P I,
        ((if u.2 = v.2 then 0 else (1 : ℝ)) +
          (priceCoeff d + 1) * (if u.1 = v.1 then 0 else (1 : ℝ))) * m {(u, v)} := by
  have hmain := cost_ge m d 1 (priceCoeff d + 1) hcard hm0 hfeas zero_le_one (by linarith)
  have hsum : (1 : ℝ) + (priceCoeff d + 1) = priceCoeff d + 2 := by ring
  have hcongr :
      ∑ u : P I, ∑ v : P I,
        ((if u.2 = v.2 then 0 else (1 : ℝ)) +
          (if u.1 = v.1 then 0 else priceCoeff d + 1)) * baseProj m u v =
      ∑ u : P I, ∑ v : P I,
        ((if u.2 = v.2 then 0 else (1 : ℝ)) +
          (priceCoeff d + 1) * (if u.1 = v.1 then 0 else (1 : ℝ))) * m {(u, v)} := by
    refine Finset.sum_congr rfl fun u _ => ?_
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h1 : u.1 = v.1 <;> simp [h1, baseProj]
  rw [hsum, hcongr] at hmain
  exact hmain

#print axioms priceCoeff_le_two_pow
#print axioms priceCoeff_le_factorial
#print axioms mass_le_sum_sharp
#print axioms sharp_defect_ge_one
#print axioms sharp_defect_two_pow_ge_one
#print axioms sharp_defect_factorial_ge_one
#print axioms sharp_defect_le_two
#print axioms cost_ge
#print axioms objective_ge_of_le_two
#print axioms objective_ge

end Main

end PrismSharpPrice
