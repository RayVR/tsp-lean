import WalkPeriods

/-!
# The three possibilities at four thirds

A strict improvement permits all sufficiently large list sizes.
At equality the list sizes have an eventual period. Above the threshold one
metric excludes all positive list sizes.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts TSPRealTours

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}

/-- At a fixed rational point, a strict bound on one list suffices for each
sufficiently large list size. The threshold depends on the length of the list. -/
theorem WalkPacking.strict_after (hx : SubtourFeasible x)
    {d : ℕ} (hd : 0 < d) (hden : ∀ u v, ∃ m : ℕ, (d : ℝ) * x u v = m)
    {q p : ℕ} (hq : 0 < q) (hw : WalkPacking x q p) (hgap : 3 * p < 4 * q)
    (m : ℕ) (hm : 3 * d * q * q ≤ m) :
    WalkPacking x m (4 / 3 * m) := by
  choose D hD using hden
  have hfull (a : ℕ) := walk_packing_diagonal hx hd (fun e => D e.1 e.2) hD a
  have hrep (n : ℕ) : WalkPacking x (n * q) ↑(n * p) := by
    induction n with
    | zero => simpa using hfull 0
    | succ n ih => simpa only [Nat.succ_mul,Nat.cast_add] using ih.add hw
  let a := m % q
  let n := m / q
  have ha : a < q := Nat.mod_lt m hq
  have hn : 3 * d * q ≤ n := (Nat.le_div_iff_mul_le hq).mpr hm
  have heq : a + n * q = m := by simpa [a,n,mul_comm] using Nat.mod_add_div m q
  have hbound : 3 * (d * a + n * p) ≤ 4 * m := by
    have hleft := (Nat.mul_le_mul_left (3 * d) ha.le).trans hn
    have hright := Nat.mul_le_mul_left n (show 3 * p + 1 ≤ 4 * q from hgap)
    rw [← heq]
    nlinarith
  have h := (hfull a).add (hrep n)
  rw [heq] at h
  refine h.mono hx ?_
  have hb : (3 : ℝ) * ((d : ℝ) * a + ↑(n * p)) ≤ 4 * m := by exact_mod_cast hbound
  linarith

#print axioms WalkPacking.strict_after

/-- One metric gives the lower bound. One list gives the upper bound. -/
theorem four_thirds_walk_cases (hn : 3 ≤ Fintype.card V) (r : V) (hx : SubtourFeasible x)
    {d : ℕ} (hd : 0 < d) (hden : ∀ u v, ∃ m : ℕ, (d : ℝ) * x u v = m) :
    ∃ q p : ℕ, 0 < q ∧ WalkPacking x q p ∧
      (∃ c : V → V → ℝ, (∀ i j, c i j = c j i) ∧ (∀ i, c i i = 0) ∧
        (∀ i j k, c i k ≤ c i j + c j k) ∧ objective c x = 1 ∧
        ∀ L, IsTour r L → (p : ℝ) / q ≤ pathCost c r L r) ∧
      ((3 * p < 4 * q ∧ ∀ k, d * q * q ≤ k → WalkBudget x k) ∨
       (3 * p = 4 * q ∧ WalkBudget x q ∧ ∃ N, ∀ k, N ≤ k →
          (WalkBudget x (k + q) ↔ WalkBudget x k)) ∨
       (4 * q < 3 * p ∧ ∀ k, 0 < k → ¬WalkBudget x k)) := by
  obtain ⟨q,p,hq,hw,hlo,⟨N,hper⟩,c,_,hs,hz,ht,hx1,hl,_⟩ :=
    sharp_walk_period hn r hx hd hden
  refine ⟨q,p,hq,hw,⟨c,hs,hz,ht,hx1,hl⟩,?_⟩
  rcases lt_trichotomy (3 * p) (4 * q) with hgap|he|hgap
  · left
    refine ⟨hgap, fun k hk => ?_⟩
    have h := hw.strict_after hx hd hden hq hgap (3 * k) (by
      simpa only [mul_assoc] using Nat.mul_le_mul_left 3 hk)
    unfold WalkBudget
    convert h using 1
    push_cast
    ring
  · right
    left
    have hstep (k : ℕ) : WalkBudget x (k+q) ↔
        WalkPacking x (3*k + q + q + q) ↑(4*k + p + p + p) := by
      unfold WalkBudget
      rw [show 3 * (k+q) = 3*k + q + q + q by omega,
        show 4*k + p + p + p = 4 * (k+q) by omega]
      push_cast
      rfl
    refine ⟨he,?_,N,fun k hk => ?_⟩
    · have hg := (hw.add hw).add hw
      rw [show q + q + q = 3*q by omega, ← Nat.cast_add, ← Nat.cast_add,
        show p+p+p = 4*q by omega, Nat.cast_mul, Nat.cast_ofNat] at hg
      exact hg
    rw [hstep, hper _ (by omega), hper _ (by omega), hper _ (by omega)]
    unfold WalkBudget
    push_cast
    rfl
  right
  right
  refine ⟨hgap,fun k hk H => ?_⟩
  have hl' := hlo (m := 3*k) (b := 4*k) (by simpa [WalkBudget] using H)
  nlinarith [Nat.mul_lt_mul_of_pos_right hgap hk]

#print axioms four_thirds_walk_cases

end RailBridge.Subdivision
