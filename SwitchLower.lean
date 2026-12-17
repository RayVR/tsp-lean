import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open scoped BigOperators

namespace SwitchLower

noncomputable section

/-- Vertex set with `k` indices in each of two rows. -/
abbrev V (k : ℕ) := Fin k × Bool

/-- Condition that four vertices are pairwise different. -/
def PairwiseDistinct4 {α : Type*} (u v x y : α) : Prop :=
  u ≠ v ∧ u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y ∧ x ≠ y

/-- Four-vertex switch imbalance of a cost table. -/
def switchVal {α : Type*} (c : α → α → ℝ) (u v x y : α) : ℝ :=
  c u v + c x y - c u x - c v y

/-- Step indicator for cross-row pairs. -/
def stepCost {k : ℕ} (i j : Fin k) : ℝ :=
  if i ≤ j then 1 else 0

/-- Symmetric table with `1 / 2` in each row and `stepCost` between rows. -/
def halfCost (k : ℕ) : V k → V k → ℝ
  | (_, false), (_, false) => (1 : ℝ) / 2
  | (_, true), (_, true) => (1 : ℝ) / 2
  | (i, false), (j, true) => stepCost i j
  | (j, true), (i, false) => stepCost i j

/-- Mean-matched vertex potential for the step table of size `k`. -/
def optPot (k : ℕ) : V k → ℝ
  | (i, false) => (3 * (k : ℝ) - 1) / (4 * (k : ℝ)) - (i : ℝ) / (k : ℝ)
  | (j, true) => (3 - (k : ℝ)) / (4 * (k : ℝ)) + (j : ℝ) / (k : ℝ)

/-- Symmetric table with potential sums in each row and `stepCost` between rows. -/
def sharpCost (k : ℕ) : V k → V k → ℝ
  | (i, false), (j, false) => optPot k (i, false) + optPot k (j, false)
  | (i, true), (j, true) => optPot k (i, true) + optPot k (j, true)
  | (i, false), (j, true) => stepCost i j
  | (j, true), (i, false) => stepCost i j

/-- Cyclic predecessor on `Fin k`. -/
def cycPrev {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin k :=
  if h : i.val = 0 then ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
  else ⟨i.val - 1, by omega⟩

/-- Cyclic successor on `Fin k`. -/
def cycNext {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin k :=
  if h : i.val + 1 < k then ⟨i.val + 1, h⟩
  else ⟨0, hk⟩

/-- Cyclic shift permutation on `Fin k`. -/
def cycPrevEquiv {k : ℕ} (hk : 0 < k) : Fin k ≃ Fin k where
  toFun := cycPrev hk
  invFun := cycNext hk
  left_inv i := by
    by_cases h0 : i.val = 0
    · ext
      have hnot : ¬ (k - 1 + 1 < k) := by omega
      simp [cycPrev, cycNext, h0, hnot]
    · ext
      have hlt : i.val - 1 + 1 < k := by omega
      simp [cycPrev, cycNext, h0, hlt]
      omega
  right_inv i := by
    by_cases h1 : i.val + 1 < k
    · ext
      simp [cycPrev, cycNext, h1]
    · ext
      simp [cycPrev, cycNext, h1]
      omega

/-- Reversal permutation on `Fin k`. -/
def revEquiv (k : ℕ) : Fin k ≃ Fin k where
  toFun i := ⟨k - 1 - i.val, by omega⟩
  invFun i := ⟨k - 1 - i.val, by omega⟩
  left_inv i := by ext; dsimp; omega
  right_inv i := by ext; dsimp; omega

private lemma stepCost_bounds {k : ℕ} (i j : Fin k) :
    0 ≤ stepCost i j ∧ stepCost i j ≤ 1 := by
  dsimp [stepCost]
  split_ifs <;> constructor <;> norm_num

private lemma stepCost_rect_abs_le_one {k : ℕ} (i₁ i₂ j₁ j₂ : Fin k) :
    |stepCost i₁ j₁ + stepCost i₂ j₂ - stepCost i₁ j₂ - stepCost i₂ j₁| ≤ 1 := by
  dsimp [stepCost]
  rw [abs_le]
  by_cases h11 : i₁ ≤ j₁ <;> by_cases h22 : i₂ ≤ j₂ <;>
    by_cases h12 : i₁ ≤ j₂ <;> by_cases h21 : i₂ ≤ j₁
  all_goals
    simp only [h11, h22, h12, h21, ↓reduceIte]
    first
    | (constructor <;> linarith)
    | (exfalso; simp only [Fin.le_def] at h11 h22 h12 h21; omega)

private lemma sum_stepCost_cycPrev {k : ℕ} (hk : 0 < k) :
    ∑ i : Fin k, stepCost i (cycPrev hk i) = 1 := by
  have hterm : ∀ i : Fin k,
      stepCost i (cycPrev hk i) = if i = ⟨0, hk⟩ then (1 : ℝ) else 0 := by
    intro i
    dsimp [stepCost, cycPrev]
    by_cases h0 : i.val = 0
    · have hi : i = ⟨0, hk⟩ := Fin.ext h0
      subst hi
      simp
    · have hi : i ≠ ⟨0, hk⟩ := fun h => h0 (congrArg Fin.val h)
      simp only [h0, ↓reduceDIte, hi, ↓reduceIte]
      have hnot : ¬ (i ≤ (⟨i.val - 1, by omega⟩ : Fin k)) := by
        simp only [Fin.le_def]
        omega
      simp [hnot]
  simp_rw [hterm]
  simp

private lemma cross_exists_switch_eq_one {k : ℕ} (hk : 2 ≤ k)
    (c : V k → V k → ℝ)
    (hcross : ∀ i j : Fin k, c (i, false) (j, true) = stepCost i j)
    (hcross' : ∀ i j : Fin k, c (j, true) (i, false) = stepCost i j) :
    ∃ u v x y : V k, PairwiseDistinct4 u v x y ∧ |switchVal c u v x y| = 1 := by
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  refine ⟨(i0, false), (i0, true), (i1, true), (i1, false), ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro h
      have h01 : i0.val = i1.val := congrArg (fun p : V k => p.1.val) h
      simp [i0, i1] at h01
    · intro h
      have h01 : i0.val = i1.val := congrArg (fun p : V k => p.1.val) h
      simp [i0, i1] at h01
    · simp
    · simp
  · dsimp [switchVal]
    rw [hcross i0 i0, hcross' i1 i1, hcross i0 i1, hcross' i1 i0]
    have h00 : i0 ≤ i0 := le_rfl
    have h11 : i1 ≤ i1 := le_rfl
    have h01 : i0 ≤ i1 := by simp [Fin.le_def, i0, i1]
    have h10 : ¬ (i1 ≤ i0) := by simp [Fin.le_def, i0, i1]
    simp [stepCost, h00, h11, h01, h10]

/-- Each off-diagonal potential fit obeys the elementary four-point lower bound. -/
theorem four_point_lower_bound {α : Type*}
    (c : α → α → ℝ) (p : α → ℝ) (ε : ℝ)
    (hp : ∀ a b : α, a ≠ b → |c a b - p a - p b| ≤ ε)
    {u v x y : α} (hdist : PairwiseDistinct4 u v x y) :
    |switchVal c u v x y| ≤ 4 * ε := by
  rcases hdist with ⟨huv, hux, _, _, hvy, hxy⟩
  have h1 := abs_le.mp (hp u v huv)
  have h2 := abs_le.mp (hp x y hxy)
  have h3 := abs_le.mp (hp u x hux)
  have h4 := abs_le.mp (hp v y hvy)
  rw [abs_le]
  dsimp [switchVal]
  constructor <;> linarith

/-- The cost table `halfCost` is symmetrical. -/
theorem halfCost_symm (k : ℕ) (u v : V k) : halfCost k u v = halfCost k v u := by
  rcases u with ⟨i, bu⟩
  rcases v with ⟨j, bv⟩
  cases bu <;> cases bv <;> rfl

/-- Each four-vertex switch of `halfCost` has absolute value less than or equal to `1`. -/
theorem halfCost_switch_le_one (k : ℕ) (u v x y : V k) :
    |switchVal (halfCost k) u v x y| ≤ 1 := by
  rcases u with ⟨iu, bu⟩
  rcases v with ⟨iv, bv⟩
  rcases x with ⟨ix, bx⟩
  rcases y with ⟨iy, by_⟩
  cases bu <;> cases bv <;> cases bx <;> cases by_
  · dsimp [switchVal, halfCost]; norm_num
  · dsimp [switchVal, halfCost]
    have h1 := stepCost_bounds ix iy
    have h2 := stepCost_bounds iv iy
    rw [abs_le]; constructor <;> linarith
  · dsimp [switchVal, halfCost]
    have h1 := stepCost_bounds iy ix
    have h2 := stepCost_bounds iu ix
    rw [abs_le]; constructor <;> linarith
  · dsimp [switchVal, halfCost]
    have h1 := stepCost_bounds iu ix
    have h2 := stepCost_bounds iv iy
    rw [abs_le]; constructor <;> linarith
  · dsimp [switchVal, halfCost]
    have h1 := stepCost_bounds iu iv
    have h2 := stepCost_bounds iy iv
    rw [abs_le]; constructor <;> linarith
  · dsimp [switchVal, halfCost]
    have h1 := stepCost_bounds iu iv
    have h2 := stepCost_bounds ix iy
    rw [abs_le]; constructor <;> linarith
  · simpa [switchVal, halfCost] using stepCost_rect_abs_le_one iu iy iv ix
  · dsimp [switchVal, halfCost]
    have h1 := stepCost_bounds iu iv
    have h2 := stepCost_bounds iu ix
    rw [abs_le]; constructor <;> linarith
  · dsimp [switchVal, halfCost]
    have h1 := stepCost_bounds iv iu
    have h2 := stepCost_bounds ix iu
    rw [abs_le]; constructor <;> linarith
  · have hrect :
        switchVal (halfCost k) (iu, true) (iv, false) (ix, false) (iy, true) =
          stepCost iv iu + stepCost ix iy - stepCost iv iy - stepCost ix iu := by
      dsimp [switchVal, halfCost]
      ring
    rw [hrect]
    exact stepCost_rect_abs_le_one iv ix iu iy
  · dsimp [switchVal, halfCost]
    have h1 := stepCost_bounds iv iu
    have h2 := stepCost_bounds iy ix
    rw [abs_le]; constructor <;> linarith
  · dsimp [switchVal, halfCost]
    have h1 := stepCost_bounds iv iu
    have h2 := stepCost_bounds iv iy
    rw [abs_le]; constructor <;> linarith
  · dsimp [switchVal, halfCost]
    have h1 := stepCost_bounds ix iu
    have h2 := stepCost_bounds iy iv
    rw [abs_le]; constructor <;> linarith
  · dsimp [switchVal, halfCost]
    have h1 := stepCost_bounds ix iy
    have h2 := stepCost_bounds ix iu
    rw [abs_le]; constructor <;> linarith
  · dsimp [switchVal, halfCost]
    have h1 := stepCost_bounds iy ix
    have h2 := stepCost_bounds iy iv
    rw [abs_le]; constructor <;> linarith
  · dsimp [switchVal, halfCost]; norm_num

/-- For `k ≥ 2`, `halfCost` has four pairwise different vertices with switch imbalance `1`. -/
theorem halfCost_exists_switch_eq_one {k : ℕ} (hk : 2 ≤ k) :
    ∃ u v x y : V k, PairwiseDistinct4 u v x y ∧ |switchVal (halfCost k) u v x y| = 1 :=
  cross_exists_switch_eq_one hk (halfCost k) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Each cost table with cross-row entries equal to `stepCost` satisfies `(k - 1) ≤ 2 * k * ε`. -/
theorem cross_step_potential_lower {k : ℕ} (hk : 2 ≤ k)
    (c : V k → V k → ℝ)
    (hcross : ∀ i j : Fin k, c (i, false) (j, true) = stepCost i j)
    (p : V k → ℝ) (ε : ℝ)
    (hp : ∀ u v : V k, u ≠ v → |c u v - p u - p v| ≤ ε) :
    ((k : ℝ) - 1) ≤ 2 * (k : ℝ) * ε := by
  have hk0 : 0 < k := by omega
  have hdiag : ∀ i : Fin k, 1 - p (i, false) - p (i, true) ≤ ε := by
    intro i
    have hne : (i, false) ≠ (i, true) := by simp
    have h := (abs_le.mp (hp (i, false) (i, true) hne)).2
    have hci : c (i, false) (i, true) = 1 := by
      rw [hcross i i]
      simp [stepCost]
    linarith
  have hcyc : ∀ i : Fin k,
      p (i, false) + p (cycPrev hk0 i, true) - stepCost i (cycPrev hk0 i) ≤ ε := by
    intro i
    have hne : (i, false) ≠ (cycPrev hk0 i, true) := by simp
    have h := (abs_le.mp (hp (i, false) (cycPrev hk0 i, true) hne)).1
    rw [hcross i (cycPrev hk0 i)] at h
    linarith
  have hsum1 : ∑ i : Fin k, (1 - p (i, false) - p (i, true)) ≤ ∑ _i : Fin k, ε :=
    Finset.sum_le_sum fun i _ => hdiag i
  have hsum2 :
      ∑ i : Fin k, (p (i, false) + p (cycPrev hk0 i, true) - stepCost i (cycPrev hk0 i)) ≤
        ∑ _i : Fin k, ε :=
    Finset.sum_le_sum fun i _ => hcyc i
  have hperm :
      ∑ i : Fin k, p (cycPrev hk0 i, true) = ∑ j : Fin k, p (j, true) :=
    Equiv.sum_comp (cycPrevEquiv hk0) (fun j : Fin k => p (j, true))
  have hstep : ∑ i : Fin k, stepCost i (cycPrev hk0 i) = 1 :=
    sum_stepCost_cycPrev hk0
  have hs1 :
      ∑ i : Fin k, (1 - p (i, false) - p (i, true)) =
        (k : ℝ) - (∑ i : Fin k, p (i, false)) - (∑ i : Fin k, p (i, true)) := by
    simp [Finset.sum_sub_distrib]
  have hs2 :
      ∑ i : Fin k, (p (i, false) + p (cycPrev hk0 i, true) - stepCost i (cycPrev hk0 i)) =
        (∑ i : Fin k, p (i, false)) + (∑ i : Fin k, p (i, true)) - 1 := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hperm, hstep]
  have hconst : ∑ _i : Fin k, ε = (k : ℝ) * ε := by
    simp
  rw [hs1, hconst] at hsum1
  rw [hs2, hconst] at hsum2
  linarith

/-- Each off-diagonal potential fit of `halfCost` satisfies `(k - 1) ≤ 2 * k * ε`. -/
theorem halfCost_potential_lower {k : ℕ} (hk : 2 ≤ k)
    (p : V k → ℝ) (ε : ℝ)
    (hp : ∀ u v : V k, u ≠ v → |halfCost k u v - p u - p v| ≤ ε) :
    ((k : ℝ) - 1) ≤ 2 * (k : ℝ) * ε :=
  cross_step_potential_lower hk (halfCost k) (fun _ _ => rfl) p ε hp

/-- Shift formula that connects `optPot` to the unshifted linear potentials. -/
theorem optPot_eq_shifted {k : ℕ} (hk : 0 < k) (i : Fin k) :
    optPot k (i, false) = (1 / 2 - (i : ℝ) / (k : ℝ)) + ((k : ℝ) - 1) / (4 * (k : ℝ)) ∧
    optPot k (i, true) = (1 / (2 * (k : ℝ)) + (i : ℝ) / (k : ℝ)) - ((k : ℝ) - 1) / (4 * (k : ℝ)) := by
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  constructor <;> (dsimp [optPot]; field_simp [hkR]; ring)

/-- Cross-row sum of `optPot` equals `1 / 2 + 1 / (2 * k) + (j - i) / k`. -/
theorem optPot_cross_sum {k : ℕ} (hk : 0 < k) (i j : Fin k) :
    optPot k (i, false) + optPot k (j, true) =
      1 / 2 + 1 / (2 * (k : ℝ)) + ((j : ℝ) - (i : ℝ)) / (k : ℝ) := by
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  dsimp [optPot]
  field_simp [hkR]
  ring

/-- The two rows of `optPot` have equal sums and thus equal means. -/
theorem optPot_row_sum_eq (k : ℕ) :
    ∑ i : Fin k, optPot k (i, false) = ∑ j : Fin k, optPot k (j, true) := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    have hrev : ∀ j : Fin k, optPot k (revEquiv k j, false) = optPot k (j, true) := by
      intro j
      dsimp [optPot, revEquiv]
      have hcast : ((k - 1 - j.val : ℕ) : ℝ) = (k : ℝ) - 1 - (j.val : ℝ) := by
        have h1 : j.val ≤ k - 1 := by omega
        have h2 : 1 ≤ k := by omega
        rw [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_one]
      rw [hcast]
      field_simp [hkR]
      ring
    calc
      ∑ i : Fin k, optPot k (i, false)
          = ∑ j : Fin k, optPot k (revEquiv k j, false) :=
            (Equiv.sum_comp (revEquiv k) (fun i : Fin k => optPot k (i, false))).symm
      _ = ∑ j : Fin k, optPot k (j, true) :=
            Finset.sum_congr rfl fun j _ => hrev j

/-- Each row of `optPot` has sum `(k + 1) / 4`. -/
theorem optPot_row_sums {k : ℕ} (hk : 0 < k) :
    (∑ i : Fin k, optPot k (i, false)) = ((k : ℝ) + 1) / 4 ∧
    (∑ j : Fin k, optPot k (j, true)) = ((k : ℝ) + 1) / 4 := by
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  have heq := optPot_row_sum_eq k
  have htotal :
      (∑ i : Fin k, optPot k (i, false)) + (∑ i : Fin k, optPot k (i, true)) =
        ((k : ℝ) + 1) / 2 := by
    rw [← Finset.sum_add_distrib]
    have hpair : ∀ i : Fin k,
        optPot k (i, false) + optPot k (i, true) = 1 / 2 + 1 / (2 * (k : ℝ)) := by
      intro i
      rw [optPot_cross_sum hk i i]
      ring
    simp_rw [hpair]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hkR]
    ring
  constructor <;> linarith

/-- For `k = 2`, `optPot 2` reaches the lower bound `1 / 4` on `halfCost 2`. -/
theorem halfCost_two_attained :
    ∀ u v : V 2, u ≠ v → |halfCost 2 u v - optPot 2 u - optPot 2 v| ≤ (1 : ℝ) / 4 := by
  intro u v huv
  rcases u with ⟨⟨i, hi⟩, bu⟩
  rcases v with ⟨⟨j, hj⟩, bv⟩
  have hi2 : i = 0 ∨ i = 1 := by omega
  have hj2 : j = 0 ∨ j = 1 := by omega
  rcases hi2 with rfl | rfl <;> rcases hj2 with rfl | rfl <;> cases bu <;> cases bv
  all_goals
    try (exfalso; exact huv rfl)
  all_goals
    simp only [halfCost, optPot, stepCost, Fin.le_def]
    rw [abs_le]
    constructor <;> norm_num

/-- For `k ≥ 3`, no vertex potential reaches `(k - 1) / (2 * k)` on `halfCost`. -/
theorem halfCost_not_attained_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    ¬ ∃ p : V k → ℝ, ∀ u v : V k, u ≠ v →
      |halfCost k u v - p u - p v| ≤ ((k : ℝ) - 1) / (2 * (k : ℝ)) := by
  rintro ⟨p, hp⟩
  have hk0 : 0 < k := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hkR : (k : ℝ) ≠ 0 := ne_of_gt hkpos
  let ε : ℝ := ((k : ℝ) - 1) / (2 * (k : ℝ))
  have h2kε : 2 * (k : ℝ) * ε = (k : ℝ) - 1 := by
    dsimp [ε]
    field_simp [hkR]
  let d₁ : Fin k → ℝ := fun i => ε - (1 - p (i, false) - p (i, true))
  let d₂ : Fin k → ℝ := fun i =>
    ε - (p (i, false) + p (cycPrev hk0 i, true) - stepCost i (cycPrev hk0 i))
  have hd₁_nonneg : ∀ i : Fin k, 0 ≤ d₁ i := by
    intro i
    have hne : (i, false) ≠ (i, true) := by simp
    have h := (abs_le.mp (hp (i, false) (i, true) hne)).2
    have hci : halfCost k (i, false) (i, true) = 1 := by simp [halfCost, stepCost]
    dsimp [d₁, ε]
    linarith
  have hd₂_nonneg : ∀ i : Fin k, 0 ≤ d₂ i := by
    intro i
    have hne : (i, false) ≠ (cycPrev hk0 i, true) := by simp
    have h := (abs_le.mp (hp (i, false) (cycPrev hk0 i, true) hne)).1
    have hci : halfCost k (i, false) (cycPrev hk0 i, true) = stepCost i (cycPrev hk0 i) := rfl
    dsimp [d₂, ε]
    linarith
  have hsum_zero : ∑ i : Fin k, (d₁ i + d₂ i) = 0 := by
    have hperm :
        ∑ i : Fin k, p (cycPrev hk0 i, true) = ∑ j : Fin k, p (j, true) :=
      Equiv.sum_comp (cycPrevEquiv hk0) (fun j : Fin k => p (j, true))
    have hstep : ∑ i : Fin k, stepCost i (cycPrev hk0 i) = 1 :=
      sum_stepCost_cycPrev hk0
    have hs1 :
        ∑ i : Fin k, d₁ i =
          (k : ℝ) * ε - (k : ℝ) + (∑ i : Fin k, p (i, false)) + (∑ i : Fin k, p (i, true)) := by
      have hrew : ∀ i : Fin k, d₁ i = ε - 1 + p (i, false) + p (i, true) := by
        intro i; dsimp [d₁]; ring
      simp_rw [hrew]
      simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hs2 :
        ∑ i : Fin k, d₂ i =
          (k : ℝ) * ε - (∑ i : Fin k, p (i, false)) - (∑ i : Fin k, p (i, true)) + 1 := by
      have hrew : ∀ i : Fin k,
          d₂ i = ε - p (i, false) - p (cycPrev hk0 i, true) + stepCost i (cycPrev hk0 i) := by
        intro i; dsimp [d₂]; ring
      simp_rw [hrew]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hperm, hstep]
      simp
    rw [Finset.sum_add_distrib, hs1, hs2]
    linarith
  have hall_zero : ∀ i : Fin k, d₁ i + d₂ i = 0 := by
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      add_nonneg (hd₁_nonneg j) (hd₂_nonneg j)).mp hsum_zero i (Finset.mem_univ i)
  have hdiag_eq : ∀ i : Fin k, p (i, false) + p (i, true) = 1 - ε := by
    intro i
    have h1 := hd₁_nonneg i
    have h2 := hd₂_nonneg i
    have h12 := hall_zero i
    dsimp [d₁] at h1 h12
    linarith
  have hcyc_eq : ∀ i : Fin k,
      p (i, false) + p (cycPrev hk0 i, true) = stepCost i (cycPrev hk0 i) + ε := by
    intro i
    have h1 := hd₁_nonneg i
    have h2 := hd₂_nonneg i
    have h12 := hall_zero i
    dsimp [d₂] at h2 h12
    linarith
  have hstep_gap : 1 - 2 * ε = 1 / (k : ℝ) := by
    dsimp [ε]
    field_simp [hkR]
    ring
  have hlinear : ∀ n : ℕ, (hn : n < k) →
      p (⟨n, hn⟩, false) = p (⟨0, hk0⟩, false) - (n : ℝ) / (k : ℝ) ∧
      p (⟨n, hn⟩, true) = p (⟨0, hk0⟩, true) + (n : ℝ) / (k : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro hn
      simp
    | succ m ih =>
      intro hm
      have hm0 : m < k := by omega
      obtain ⟨ihF, ihT⟩ := ih hm0
      let i0 : Fin k := ⟨m, hm0⟩
      let i1 : Fin k := ⟨m + 1, hm⟩
      have hprev : cycPrev hk0 i1 = i0 := by
        ext
        simp [cycPrev, i0, i1]
      have hsc : stepCost i1 i0 = 0 := by
        dsimp [stepCost, i0, i1]
        have hnot : ¬ ((⟨m + 1, hm⟩ : Fin k) ≤ ⟨m, hm0⟩) := by
          simp only [Fin.le_def]; omega
        simp [hnot]
      have hd0 : p (i0, false) + p (i0, true) = 1 - ε := hdiag_eq i0
      have hd1 : p (i1, false) + p (i1, true) = 1 - ε := hdiag_eq i1
      have hc1 : p (i1, false) + p (i0, true) = ε := by
        have h := hcyc_eq i1
        rw [hprev, hsc, zero_add] at h
        exact h
      have hincF : p (i1, false) = p (i0, false) - 1 / (k : ℝ) := by linarith
      have hincT : p (i1, true) = p (i0, true) + 1 / (k : ℝ) := by linarith
      constructor
      · change p (i1, false) = p (⟨0, hk0⟩, false) - ((m + 1 : ℕ) : ℝ) / (k : ℝ)
        rw [hincF, ihF, Nat.cast_succ]
        field_simp [hkR]
        ring
      · change p (i1, true) = p (⟨0, hk0⟩, true) + ((m + 1 : ℕ) : ℝ) / (k : ℝ)
        rw [hincT, ihT, Nat.cast_succ]
        field_simp [hkR]
        ring
  let f0 : Fin k := ⟨0, hk0⟩
  let f1 : Fin k := ⟨1, by omega⟩
  let t0 : Fin k := ⟨k - 2, by omega⟩
  let t1 : Fin k := ⟨k - 1, by omega⟩
  have hneF : (f0, false) ≠ (f1, false) := by
    intro h
    have hval : f0.val = f1.val := congrArg (fun q : V k => q.1.val) h
    simp [f0, f1] at hval
  have hneT : (t0, true) ≠ (t1, true) := by
    intro h
    have hval : t0.val = t1.val := congrArg (fun q : V k => q.1.val) h
    dsimp [t0, t1] at hval
    omega
  have hF_ub : p (f0, false) + p (f1, false) - (1 : ℝ) / 2 ≤ ε := by
    have h := (abs_le.mp (hp (f0, false) (f1, false) hneF)).1
    have hc : halfCost k (f0, false) (f1, false) = (1 : ℝ) / 2 := rfl
    dsimp [ε]
    linarith
  have hT_ub : p (t0, true) + p (t1, true) - (1 : ℝ) / 2 ≤ ε := by
    have h := (abs_le.mp (hp (t0, true) (t1, true) hneT)).1
    have hc : halfCost k (t0, true) (t1, true) = (1 : ℝ) / 2 := rfl
    dsimp [ε]
    linarith
  have hf1 := (hlinear 1 (by omega)).1
  have ht0 := (hlinear (k - 2) (by omega)).2
  have ht1 := (hlinear (k - 1) (by omega)).2
  have h0sum : p (f0, false) + p (f0, true) = 1 - ε := hdiag_eq f0
  have hcast2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat]
  have hcast1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hsum_pot :
      (p (f0, false) + p (f1, false)) + (p (t0, true) + p (t1, true)) =
        2 * (1 - ε) + ((k : ℝ) - 2) / (k : ℝ) + ((k : ℝ) - 1) / (k : ℝ) - 1 / (k : ℝ) := by
    change (p (f0, false) + p (⟨1, by omega⟩, false)) +
        (p (⟨k - 2, by omega⟩, true) + p (⟨k - 1, by omega⟩, true)) = _
    rw [hf1, ht0, ht1, hcast2, hcast1]
    simp only [Nat.cast_one]
    linarith
  have hineq :
      2 * (1 - ε) + ((k : ℝ) - 2) / (k : ℝ) + ((k : ℝ) - 1) / (k : ℝ) - 1 / (k : ℝ) - 1 ≤
        2 * ε := by
    linarith
  have hmul :
      (k : ℝ) * (2 * (1 - ε) + ((k : ℝ) - 2) / (k : ℝ) + ((k : ℝ) - 1) / (k : ℝ) -
        1 / (k : ℝ) - 1) ≤ (k : ℝ) * (2 * ε) :=
    mul_le_mul_of_nonneg_left hineq (le_of_lt hkpos)
  have hsimp :
      (k : ℝ) * (2 * (1 - ε) + ((k : ℝ) - 2) / (k : ℝ) + ((k : ℝ) - 1) / (k : ℝ) -
        1 / (k : ℝ) - 1) = 3 * (k : ℝ) - 4 - 2 * (k : ℝ) * ε := by
    field_simp [hkR]
    ring
  have hmul2 : (k : ℝ) * (2 * ε) = 2 * (k : ℝ) * ε := by ring
  rw [hsimp, hmul2, h2kε] at hmul
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith

/-- The cost table `sharpCost` is symmetrical. -/
theorem sharpCost_symm (k : ℕ) (u v : V k) : sharpCost k u v = sharpCost k v u := by
  rcases u with ⟨i, bu⟩
  rcases v with ⟨j, bv⟩
  cases bu <;> cases bv
  · dsimp [sharpCost]; ring
  · rfl
  · rfl
  · dsimp [sharpCost]; ring

/-- Potential residual of `sharpCost` at `optPot`. -/
def sharpRes (k : ℕ) (u v : V k) : ℝ :=
  sharpCost k u v - optPot k u - optPot k v

private lemma sharpRes_false_false (k : ℕ) (i j : Fin k) :
    sharpRes k (i, false) (j, false) = 0 := by
  dsimp [sharpRes, sharpCost]; ring

private lemma sharpRes_true_true (k : ℕ) (i j : Fin k) :
    sharpRes k (i, true) (j, true) = 0 := by
  dsimp [sharpRes, sharpCost]; ring

private lemma sharpRes_cross_abs_le {k : ℕ} (hk : 2 ≤ k) (i j : Fin k) :
    |stepCost i j - (optPot k (i, false) + optPot k (j, true))| ≤
      ((k : ℝ) - 1) / (2 * (k : ℝ)) := by
  have hk0 : 0 < k := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hkR : (k : ℝ) ≠ 0 := ne_of_gt hkpos
  rw [optPot_cross_sum hk0 i j]
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
  have hi_le : (i : ℝ) ≤ (k : ℝ) - 1 := by
    have h : i.val + 1 ≤ k := i.isLt
    have h' : (i.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h
    linarith
  have hj_le : (j : ℝ) ≤ (k : ℝ) - 1 := by
    have h : j.val + 1 ≤ k := j.isLt
    have h' : (j.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h
    linarith
  dsimp [stepCost]
  rw [abs_le]
  split_ifs with hij
  · have hijR : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    have hdiff_lo : (0 : ℝ) ≤ (j : ℝ) - (i : ℝ) := by linarith
    have hdiff_hi : (j : ℝ) - (i : ℝ) ≤ (k : ℝ) - 1 := by linarith
    constructor
    · rw [le_sub_iff_add_le]
      have h1 : (2 * (k : ℝ)) * (-( ((k : ℝ) - 1) / (2 * (k : ℝ)) ) +
          (1 / 2 + 1 / (2 * (k : ℝ)) + ((j : ℝ) - (i : ℝ)) / (k : ℝ))) =
          2 + 2 * ((j : ℝ) - (i : ℝ)) := by
        field_simp [hkR]; ring
      have h2 : (2 * (k : ℝ)) * (-( ((k : ℝ) - 1) / (2 * (k : ℝ)) ) +
          (1 / 2 + 1 / (2 * (k : ℝ)) + ((j : ℝ) - (i : ℝ)) / (k : ℝ))) ≤
          (2 * (k : ℝ)) * 1 := by
        rw [h1]; linarith
      exact le_of_mul_le_mul_left h2 (by positivity)
    · have h1 : (2 * (k : ℝ)) * (1 - (1 / 2 + 1 / (2 * (k : ℝ)) +
          ((j : ℝ) - (i : ℝ)) / (k : ℝ))) =
          (k : ℝ) - 1 - 2 * ((j : ℝ) - (i : ℝ)) := by
        field_simp [hkR]; ring
      have h2 : (2 * (k : ℝ)) * (((k : ℝ) - 1) / (2 * (k : ℝ))) = (k : ℝ) - 1 := by
        field_simp [hkR]
      have h3 : (2 * (k : ℝ)) * (1 - (1 / 2 + 1 / (2 * (k : ℝ)) +
          ((j : ℝ) - (i : ℝ)) / (k : ℝ))) ≤
          (2 * (k : ℝ)) * (((k : ℝ) - 1) / (2 * (k : ℝ))) := by
        rw [h1, h2]; linarith
      exact le_of_mul_le_mul_left h3 (by positivity)
  · have hji : j.val + 1 ≤ i.val := by
      have hlt : j.val < i.val := Nat.lt_of_not_ge hij
      omega
    have hjiR : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hji
    have hdiff_lo : (1 : ℝ) ≤ (i : ℝ) - (j : ℝ) := by linarith
    have hdiff_hi : (i : ℝ) - (j : ℝ) ≤ (k : ℝ) - 1 := by linarith
    constructor
    · have h1 : (2 * (k : ℝ)) * (-( ((k : ℝ) - 1) / (2 * (k : ℝ)) )) = -((k : ℝ) - 1) := by
        field_simp [hkR]
      have h2 : (2 * (k : ℝ)) * (0 - (1 / 2 + 1 / (2 * (k : ℝ)) +
          ((j : ℝ) - (i : ℝ)) / (k : ℝ))) =
          -(k : ℝ) - 1 + 2 * ((i : ℝ) - (j : ℝ)) := by
        field_simp [hkR]; ring
      have h3 : (2 * (k : ℝ)) * (-( ((k : ℝ) - 1) / (2 * (k : ℝ)) )) ≤
          (2 * (k : ℝ)) * (0 - (1 / 2 + 1 / (2 * (k : ℝ)) +
          ((j : ℝ) - (i : ℝ)) / (k : ℝ))) := by
        rw [h1, h2]; linarith
      exact le_of_mul_le_mul_left h3 (by positivity)
    · have h1 : (2 * (k : ℝ)) * (0 - (1 / 2 + 1 / (2 * (k : ℝ)) +
          ((j : ℝ) - (i : ℝ)) / (k : ℝ))) =
          -(k : ℝ) - 1 + 2 * ((i : ℝ) - (j : ℝ)) := by
        field_simp [hkR]; ring
      have h2 : (2 * (k : ℝ)) * (((k : ℝ) - 1) / (2 * (k : ℝ))) = (k : ℝ) - 1 := by
        field_simp [hkR]
      have h3 : (2 * (k : ℝ)) * (0 - (1 / 2 + 1 / (2 * (k : ℝ)) +
          ((j : ℝ) - (i : ℝ)) / (k : ℝ))) ≤
          (2 * (k : ℝ)) * (((k : ℝ) - 1) / (2 * (k : ℝ))) := by
        rw [h1, h2]; linarith
      exact le_of_mul_le_mul_left h3 (by positivity)

/-- For each `k ≥ 2`, `optPot k` reaches the exact bound `(k - 1) / (2 * k)` on `sharpCost k`. -/
theorem sharpCost_potential_attained {k : ℕ} (hk : 2 ≤ k) (u v : V k) :
    |sharpCost k u v - optPot k u - optPot k v| ≤ ((k : ℝ) - 1) / (2 * (k : ℝ)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnonneg : 0 ≤ ((k : ℝ) - 1) / (2 * (k : ℝ)) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    exact div_nonneg (by linarith) (by linarith)
  rcases u with ⟨i, bu⟩
  rcases v with ⟨j, bv⟩
  cases bu <;> cases bv
  · have h0 : sharpCost k (i, false) (j, false) - optPot k (i, false) - optPot k (j, false) = 0 := by
      dsimp [sharpCost]; ring
    rw [h0, abs_zero]
    exact hnonneg
  · have h := sharpRes_cross_abs_le hk i j
    simpa [sharpCost, sub_sub] using h
  · have h := sharpRes_cross_abs_le hk j i
    have heq :
        sharpCost k (i, true) (j, false) - optPot k (i, true) - optPot k (j, false) =
          stepCost j i - (optPot k (j, false) + optPot k (i, true)) := by
      dsimp [sharpCost]; ring
    rw [heq]
    exact h
  · have h0 : sharpCost k (i, true) (j, true) - optPot k (i, true) - optPot k (j, true) = 0 := by
      dsimp [sharpCost]; ring
    rw [h0, abs_zero]
    exact hnonneg

/-- Each off-diagonal potential fit of `sharpCost` satisfies `(k - 1) ≤ 2 * k * ε`. -/
theorem sharpCost_potential_lower {k : ℕ} (hk : 2 ≤ k)
    (p : V k → ℝ) (ε : ℝ)
    (hp : ∀ u v : V k, u ≠ v → |sharpCost k u v - p u - p v| ≤ ε) :
    ((k : ℝ) - 1) ≤ 2 * (k : ℝ) * ε :=
  cross_step_potential_lower hk (sharpCost k) (fun _ _ => rfl) p ε hp

private lemma sharpRes_abs_le_half {k : ℕ} (hk : 2 ≤ k) (u v : V k) :
    |sharpRes k u v| ≤ (1 : ℝ) / 2 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkR : (k : ℝ) ≠ 0 := ne_of_gt hkpos
  have h1 : |sharpRes k u v| ≤ ((k : ℝ) - 1) / (2 * (k : ℝ)) :=
    sharpCost_potential_attained hk u v
  have h2 : ((k : ℝ) - 1) / (2 * (k : ℝ)) ≤ (1 : ℝ) / 2 := by
    have hmul : (2 * (k : ℝ)) * (((k : ℝ) - 1) / (2 * (k : ℝ))) ≤ (2 * (k : ℝ)) * ((1 : ℝ) / 2) := by
      have hl : (2 * (k : ℝ)) * (((k : ℝ) - 1) / (2 * (k : ℝ))) = (k : ℝ) - 1 := by
        field_simp [hkR]
      have hr : (2 * (k : ℝ)) * ((1 : ℝ) / 2) = (k : ℝ) := by ring
      rw [hl, hr]
      linarith
    exact le_of_mul_le_mul_left hmul (by linarith)
  exact le_trans h1 h2

private lemma switchVal_sharpCost_eq_res (k : ℕ) (u v x y : V k) :
    switchVal (sharpCost k) u v x y =
      sharpRes k u v + sharpRes k x y - sharpRes k u x - sharpRes k v y := by
  dsimp [switchVal, sharpRes]
  ring

/-- Each four-vertex switch of `sharpCost` has absolute value less than or equal to `1`. -/
theorem sharpCost_switch_le_one {k : ℕ} (hk : 2 ≤ k) (u v x y : V k) :
    |switchVal (sharpCost k) u v x y| ≤ 1 := by
  rcases u with ⟨iu, bu⟩
  rcases v with ⟨iv, bv⟩
  rcases x with ⟨ix, bx⟩
  rcases y with ⟨iy, by_⟩
  cases bu <;> cases bv <;> cases bx <;> cases by_
  · rw [switchVal_sharpCost_eq_res]
    simp only [sharpRes_false_false, sharpRes_true_true]
    norm_num
  · rw [switchVal_sharpCost_eq_res]
    simp only [sharpRes_false_false, sharpRes_true_true]
    have h1 := abs_le.mp (sharpRes_abs_le_half hk (ix, false) (iy, true))
    have h2 := abs_le.mp (sharpRes_abs_le_half hk (iv, false) (iy, true))
    rw [abs_le]; constructor <;> linarith
  · rw [switchVal_sharpCost_eq_res]
    simp only [sharpRes_false_false, sharpRes_true_true]
    have h1 := abs_le.mp (sharpRes_abs_le_half hk (ix, true) (iy, false))
    have h2 := abs_le.mp (sharpRes_abs_le_half hk (iu, false) (ix, true))
    rw [abs_le]; constructor <;> linarith
  · rw [switchVal_sharpCost_eq_res]
    simp only [sharpRes_false_false, sharpRes_true_true]
    have h1 := abs_le.mp (sharpRes_abs_le_half hk (iu, false) (ix, true))
    have h2 := abs_le.mp (sharpRes_abs_le_half hk (iv, false) (iy, true))
    rw [abs_le]; constructor <;> linarith
  · rw [switchVal_sharpCost_eq_res]
    simp only [sharpRes_false_false, sharpRes_true_true]
    have h1 := abs_le.mp (sharpRes_abs_le_half hk (iu, false) (iv, true))
    have h2 := abs_le.mp (sharpRes_abs_le_half hk (iv, true) (iy, false))
    rw [abs_le]; constructor <;> linarith
  · rw [switchVal_sharpCost_eq_res]
    simp only [sharpRes_false_false, sharpRes_true_true]
    have h1 := abs_le.mp (sharpRes_abs_le_half hk (iu, false) (iv, true))
    have h2 := abs_le.mp (sharpRes_abs_le_half hk (ix, false) (iy, true))
    rw [abs_le]; constructor <;> linarith
  · simpa [switchVal, sharpCost] using stepCost_rect_abs_le_one iu iy iv ix
  · rw [switchVal_sharpCost_eq_res]
    simp only [sharpRes_false_false, sharpRes_true_true]
    have h1 := abs_le.mp (sharpRes_abs_le_half hk (iu, false) (iv, true))
    have h2 := abs_le.mp (sharpRes_abs_le_half hk (iu, false) (ix, true))
    rw [abs_le]; constructor <;> linarith
  · rw [switchVal_sharpCost_eq_res]
    simp only [sharpRes_false_false, sharpRes_true_true]
    have h1 := abs_le.mp (sharpRes_abs_le_half hk (iu, true) (iv, false))
    have h2 := abs_le.mp (sharpRes_abs_le_half hk (iu, true) (ix, false))
    rw [abs_le]; constructor <;> linarith
  · have hrect :
        switchVal (sharpCost k) (iu, true) (iv, false) (ix, false) (iy, true) =
          stepCost iv iu + stepCost ix iy - stepCost iv iy - stepCost ix iu := by
      dsimp [switchVal, sharpCost]; ring
    rw [hrect]
    exact stepCost_rect_abs_le_one iv ix iu iy
  · rw [switchVal_sharpCost_eq_res]
    simp only [sharpRes_false_false, sharpRes_true_true]
    have h1 := abs_le.mp (sharpRes_abs_le_half hk (iu, true) (iv, false))
    have h2 := abs_le.mp (sharpRes_abs_le_half hk (ix, true) (iy, false))
    rw [abs_le]; constructor <;> linarith
  · rw [switchVal_sharpCost_eq_res]
    simp only [sharpRes_false_false, sharpRes_true_true]
    have h1 := abs_le.mp (sharpRes_abs_le_half hk (iu, true) (iv, false))
    have h2 := abs_le.mp (sharpRes_abs_le_half hk (iv, false) (iy, true))
    rw [abs_le]; constructor <;> linarith
  · rw [switchVal_sharpCost_eq_res]
    simp only [sharpRes_false_false, sharpRes_true_true]
    have h1 := abs_le.mp (sharpRes_abs_le_half hk (iu, true) (ix, false))
    have h2 := abs_le.mp (sharpRes_abs_le_half hk (iv, true) (iy, false))
    rw [abs_le]; constructor <;> linarith
  · rw [switchVal_sharpCost_eq_res]
    simp only [sharpRes_false_false, sharpRes_true_true]
    have h1 := abs_le.mp (sharpRes_abs_le_half hk (ix, false) (iy, true))
    have h2 := abs_le.mp (sharpRes_abs_le_half hk (iu, true) (ix, false))
    rw [abs_le]; constructor <;> linarith
  · rw [switchVal_sharpCost_eq_res]
    simp only [sharpRes_false_false, sharpRes_true_true]
    have h1 := abs_le.mp (sharpRes_abs_le_half hk (ix, true) (iy, false))
    have h2 := abs_le.mp (sharpRes_abs_le_half hk (iv, true) (iy, false))
    rw [abs_le]; constructor <;> linarith
  · rw [switchVal_sharpCost_eq_res]
    simp only [sharpRes_false_false, sharpRes_true_true]
    norm_num

/-- For `k ≥ 2`, `sharpCost` has four pairwise different vertices with switch imbalance `1`. -/
theorem sharpCost_exists_switch_eq_one {k : ℕ} (hk : 2 ≤ k) :
    ∃ u v x y : V k, PairwiseDistinct4 u v x y ∧ |switchVal (sharpCost k) u v x y| = 1 :=
  cross_exists_switch_eq_one hk (sharpCost k) (fun _ _ => rfl) (fun _ _ => rfl)

/-- For each positive `δ`, `(k - 1) / (2 * k)` is more than `(2 - δ) * (1 / 4)` for some `k ≥ 2`. -/
theorem gap_approaches_two {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, 2 ≤ k ∧ (2 - δ) * ((1 : ℝ) / 4) < ((k : ℝ) - 1) / (2 * (k : ℝ)) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / δ)
  let k : ℕ := max n 2
  refine ⟨k, le_max_right n 2, ?_⟩
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    have : 2 ≤ k := le_max_right n 2
    exact_mod_cast (by omega : 0 < k)
  have hkR : (k : ℝ) ≠ 0 := ne_of_gt hkpos
  have hnk : (n : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (le_max_left n 2)
  have hgt : 2 / δ < (k : ℝ) := lt_of_lt_of_le hn hnk
  have hmul_δ : 2 < δ * (k : ℝ) := by
    have h := mul_lt_mul_of_pos_left hgt hδ
    have hcancel : δ * (2 / δ) = 2 := by field_simp [ne_of_gt hδ]
    linarith
  have h1 : (2 * (k : ℝ)) * ((2 - δ) * ((1 : ℝ) / 4)) <
      (2 * (k : ℝ)) * (((k : ℝ) - 1) / (2 * (k : ℝ))) := by
    have hl : (2 * (k : ℝ)) * ((2 - δ) * ((1 : ℝ) / 4)) = (k : ℝ) - (δ * (k : ℝ)) / 2 := by
      ring
    have hr : (2 * (k : ℝ)) * (((k : ℝ) - 1) / (2 * (k : ℝ))) = (k : ℝ) - 1 := by
      field_simp [hkR]
    rw [hl, hr]
    linarith
  exact lt_of_mul_lt_mul_left h1 (by linarith)

end

end SwitchLower

#print axioms SwitchLower.four_point_lower_bound
#print axioms SwitchLower.halfCost_symm
#print axioms SwitchLower.halfCost_switch_le_one
#print axioms SwitchLower.halfCost_exists_switch_eq_one
#print axioms SwitchLower.cross_step_potential_lower
#print axioms SwitchLower.halfCost_potential_lower
#print axioms SwitchLower.optPot_eq_shifted
#print axioms SwitchLower.optPot_cross_sum
#print axioms SwitchLower.optPot_row_sum_eq
#print axioms SwitchLower.optPot_row_sums
#print axioms SwitchLower.halfCost_two_attained
#print axioms SwitchLower.halfCost_not_attained_of_three_le
#print axioms SwitchLower.sharpCost_symm
#print axioms SwitchLower.sharpCost_potential_attained
#print axioms SwitchLower.sharpCost_potential_lower
#print axioms SwitchLower.sharpCost_switch_le_one
#print axioms SwitchLower.sharpCost_exists_switch_eq_one
#print axioms SwitchLower.gap_approaches_two
