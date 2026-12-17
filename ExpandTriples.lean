import TriplePush
import Mathlib.Data.Nat.Factorial.Basic

/-!
# One label for interchangeable vertices

If j positions use the label, they have m!/(m−j)! distinct choices.
Equal shares give the same total mass for each triple.
-/

namespace FractionalCuts
open Finset

/-- Use one label for all new vertices. -/
def collapse {m : ℕ} {B : Type} : Fin m ⊕ B → Option B
  | .inl _ => none
  | .inr b => some b

private def leftCount {m : ℕ} {B : Type} : Fin m ⊕ B → ℕ
  | .inl _ => 1
  | .inr _ => 0

private def repeated {X : Type} [DecidableEq X] (a b c : X) : Bool :=
  decide (a = b ∨ a = c ∨ b = c)

private theorem repeated_swap23 {X : Type} [DecidableEq X] (a b c : X) :
    repeated a b c = repeated a c b := by
  simp [repeated, eq_comm, or_comm, or_left_comm]

private theorem repeated_swap12 {X : Type} [DecidableEq X] (a b c : X) :
    repeated a b c = repeated b a c := by
  simp [repeated, eq_comm, or_comm, or_left_comm]

/-- Expand one optional label into `m` interchangeable vertices. -/
noncomputable def expand {B : Type} [DecidableEq B] (m : ℕ)
    (R : Option B → Option B → Option B → ℝ)
    (a b c : Fin m ⊕ B) : ℝ :=
  if repeated a b c then 0
  else R (collapse a) (collapse b) (collapse c) /
    (m.descFactorial (leftCount a + leftCount b + leftCount c) : ℝ)

private theorem denominator_pos {B : Type} [DecidableEq B] {m : ℕ}
    (hm : 3 ≤ m) (a b c : Fin m ⊕ B) :
    0 < m.descFactorial (leftCount a + leftCount b + leftCount c) := by
  cases a <;> cases b <;> cases c <;>
    simp [leftCount, Nat.descFactorial_succ] <;> omega

theorem expand_nonneg {B : Type} [DecidableEq B] {m : ℕ} (hm : 3 ≤ m)
    {R : Option B → Option B → Option B → ℝ}
    (hR : ∀ a b c, 0 ≤ R a b c) (a b c : Fin m ⊕ B) :
    0 ≤ expand m R a b c := by
  unfold expand
  split
  · exact le_rfl
  · have hd : (0 : ℝ) < m.descFactorial
        (leftCount a + leftCount b + leftCount c) := by
      exact_mod_cast denominator_pos hm a b c
    exact div_nonneg (hR _ _ _) hd.le

theorem expand_swap23 {B : Type} [DecidableEq B] {m : ℕ}
    {R : Option B → Option B → Option B → ℝ}
    (hR : ∀ a b c, R a b c = R a c b) (a b c : Fin m ⊕ B) :
    expand m R a b c = expand m R a c b := by
  unfold expand
  rw [repeated_swap23]
  by_cases h : repeated a c b <;>
    simp [h, hR, add_comm, add_left_comm, Nat.add_assoc]

theorem expand_swap12 {B : Type} [DecidableEq B] {m : ℕ}
    {R : Option B → Option B → Option B → ℝ}
    (hR : ∀ a b c, R a b c = R b a c) (a b c : Fin m ⊕ B) :
    expand m R a b c = expand m R b a c := by
  unfold expand
  rw [repeated_swap12]
  by_cases h : repeated b a c <;>
    simp [h, hR, add_comm, add_left_comm, Nat.add_assoc]

theorem expand_repeat {B : Type} [DecidableEq B] {m : ℕ}
    (R : Option B → Option B → Option B → ℝ) (a b : Fin m ⊕ B) :
    expand m R a a b = 0 ∧ expand m R a b a = 0 ∧ expand m R b a a = 0 := by
  simp [expand, repeated]

theorem expand_twin {B : Type} [DecidableEq B] {m : ℕ}
    (R : Option B → Option B → Option B → ℝ)
    (i j : Fin m) (a b : Fin m ⊕ B)
    (hai : a ≠ .inl i) (haj : a ≠ .inl j)
    (hbi : b ≠ .inl i) (hbj : b ≠ .inl j) :
    expand m R (.inl i) a b = expand m R (.inl j) a b := by
  unfold expand
  have hia : Sum.inl i ≠ a := Ne.symm hai
  have hib : Sum.inl i ≠ b := Ne.symm hbi
  have hja : Sum.inl j ≠ a := Ne.symm haj
  have hjb : Sum.inl j ≠ b := Ne.symm hbj
  have hi : repeated (Sum.inl i) a b = decide (a = b) := by
    simp [repeated, hia, hib]
  have hj : repeated (Sum.inl j) a b = decide (a = b) := by
    simp [repeated, hja, hjb]
  rw [hi, hj]
  simp [collapse, leftCount]

private theorem sum_away_one {m : ℕ} (i : Fin m) (z : ℝ) :
    (∑ j : Fin m, if i = j then 0 else z) = (m - 1) * z := by
  classical
  have heq (j : Fin m) : (if i = j then 0 else z) = if i ≠ j then z else 0 := by
    by_cases h : i = j <;> simp [h]
  simp_rw [heq]
  rw [← Finset.sum_filter]
  rw [show (Finset.univ.filter fun j : Fin m => i ≠ j) = Finset.univ.erase i by
    ext j
    simp [eq_comm]]
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.erase i).card = m - 1 := by simp
  rw [hcard]
  have hi := i.isLt
  have hm : 1 ≤ m := by omega
  push_cast [hm]
  rfl

private theorem sum_away_two {m : ℕ} (i j : Fin m) (hij : i ≠ j) (z : ℝ) :
    (∑ r : Fin m, if i = r ∨ j = r then 0 else z) = (m - 2) * z := by
  classical
  have heq (r : Fin m) : (if i = r ∨ j = r then 0 else z) =
      if i ≠ r ∧ j ≠ r then z else 0 := by
    by_cases hi : i = r <;> by_cases hj : j = r <;> simp [hi, hj]
  simp_rw [heq]
  rw [← Finset.sum_filter]
  rw [show (Finset.univ.filter fun r : Fin m => i ≠ r ∧ j ≠ r) =
      (Finset.univ.erase i).erase j by
    ext r
    simp [eq_comm, and_comm]]
  have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hi := i.isLt
  have hj := j.isLt
  have hm : 2 ≤ m := by omega
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ.erase i).erase j).card = m - 2 := by
    simp [Finset.card_erase_of_mem, hij, hij.symm]
    omega
  rw [hcard]
  push_cast [hm]
  rfl

private theorem sum_distinct_two {m : ℕ} (hm : 2 ≤ m) (z : ℝ) :
    (∑ i : Fin m, ∑ j : Fin m, if i = j then 0 else z) =
      (m.descFactorial 2 : ℝ) * z := by
  simp_rw [sum_away_one]
  simp [Nat.descFactorial_succ, nsmul_eq_mul]
  rw [Nat.cast_sub (by omega : 1 ≤ m)]
  ring

private theorem sum_distinct_three {m : ℕ} (hm : 3 ≤ m) (z : ℝ) :
    (∑ i : Fin m, ∑ j : Fin m, ∑ r : Fin m,
      if i = j ∨ i = r ∨ j = r then 0 else z) =
      (m.descFactorial 3 : ℝ) * z := by
  have hinner (i j : Fin m) :
      (∑ r : Fin m, if i = j ∨ i = r ∨ j = r then 0 else z) =
        if i = j then 0 else (m - 2) * z := by
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, false_or]
      exact sum_away_two i j hij z
  simp_rw [hinner]
  simp_rw [sum_away_one]
  simp [Nat.descFactorial_succ, nsmul_eq_mul]
  rw [Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_sub (by omega : 1 ≤ m)]
  ring

private theorem tensor_repeat {B : Type}
    {R : Option B → Option B → Option B → ℝ}
    (h23 : ∀ a b c, R a b c = R a c b)
    (h12 : ∀ a b c, R a b c = R b a c)
    (hdiag : ∀ v b, R v (some b) (some b) = 0) (v : Option B) (b : B) :
    R (some b) (some b) v = 0 ∧ R (some b) v (some b) = 0 := by
  constructor
  · calc
      R (some b) (some b) v = R (some b) v (some b) := h23 _ _ _
      _ = R v (some b) (some b) := h12 _ _ _
      _ = 0 := hdiag _ _
  · calc
      R (some b) v (some b) = R v (some b) (some b) := h12 _ _ _
      _ = 0 := hdiag _ _

private theorem expand_inr {B : Type} [DecidableEq B] {m : ℕ}
    {R : Option B → Option B → Option B → ℝ}
    (h23 : ∀ a b c, R a b c = R a c b)
    (h12 : ∀ a b c, R a b c = R b a c)
    (hdiag : ∀ v b, R v (some b) (some b) = 0) (a b c : B) :
    expand m R (.inr a) (.inr b) (.inr c) = R (some a) (some b) (some c) := by
  by_cases hab : a = b
  · subst b
    rw [(tensor_repeat h23 h12 hdiag (some c) a).1]
    simp [expand, repeated]
  · by_cases hac : a = c
    · subst c
      rw [(tensor_repeat h23 h12 hdiag (some b) a).2]
      simp [expand, repeated]
    · by_cases hbc : b = c
      · subst c
        rw [hdiag]
        simp [expand, repeated]
      · simp [expand, repeated, leftCount, collapse, hab, hac, hbc,
          Nat.descFactorial_succ]

private theorem sum_one_first {B : Type} [DecidableEq B] {m : ℕ}
    (hm : 3 ≤ m) {R : Option B → Option B → Option B → ℝ}
    (hdiag : ∀ v b, R v (some b) (some b) = 0) (b c : B) :
    (∑ i : Fin m, expand m R (.inl i) (.inr b) (.inr c)) =
      R none (some b) (some c) := by
  by_cases hbc : b = c
  · subst c
    simp [expand, repeated, hdiag]
  · simp [expand, repeated, leftCount, collapse, hbc, Nat.descFactorial_succ,
      nsmul_eq_mul]
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    field_simp

private theorem sum_two_first {B : Type} [DecidableEq B] {m : ℕ}
    (hm : 3 ≤ m) (R : Option B → Option B → Option B → ℝ) (b : B) :
    (∑ i : Fin m, ∑ j : Fin m, expand m R (.inl i) (.inl j) (.inr b)) =
      R none none (some b) := by
  have heq (i j : Fin m) : expand m R (.inl i) (.inl j) (.inr b) =
      if i = j then 0 else R none none (some b) / (m.descFactorial 2 : ℝ) := by
    by_cases hij : i = j <;>
      simp [expand, repeated, leftCount, collapse, hij, Nat.descFactorial_succ]
  simp_rw [heq]
  rw [sum_distinct_two (by omega) (R none none (some b) / (m.descFactorial 2 : ℝ))]
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hm1 : (m : ℝ) - 1 ≠ 0 := by
    have hm' : 1 < m := by omega
    have : (1 : ℝ) < m := by exact_mod_cast hm'
    linarith
  field_simp

private theorem sum_three {B : Type} [DecidableEq B] {m : ℕ}
    (hm : 3 ≤ m) (R : Option B → Option B → Option B → ℝ) :
    (∑ i : Fin m, ∑ j : Fin m, ∑ r : Fin m,
      expand m R (.inl i) (.inl j) (.inl r)) = R none none none := by
  have heq (i j r : Fin m) : expand m R (.inl i) (.inl j) (.inl r) =
      if i = j ∨ i = r ∨ j = r then 0
      else R none none none / (m.descFactorial 3 : ℝ) := by
    by_cases h : i = j ∨ i = r ∨ j = r <;>
      simp [expand, repeated, leftCount, collapse, h, Nat.descFactorial_succ]
  simp_rw [heq]
  rw [sum_distinct_three hm (R none none none / (m.descFactorial 3 : ℝ))]
  let i0 : Fin m := ⟨0, by omega⟩
  have hdNat := denominator_pos hm (Sum.inl i0 : Fin m ⊕ B)
    (Sum.inl i0) (Sum.inl i0)
  change 0 < m.descFactorial 3 at hdNat
  have hd : (m.descFactorial 3 : ℝ) ≠ 0 := by exact_mod_cast hdNat.ne'
  exact mul_div_cancel₀ (R none none none) hd

theorem expand_push {B : Type} [Fintype B] [DecidableEq B] {m : ℕ}
    (hm : 3 ≤ m) (R : Option B → Option B → Option B → ℝ)
    (h23 : ∀ a b c, R a b c = R a c b)
    (h12 : ∀ a b c, R a b c = R b a c)
    (hdiag : ∀ v b, R v (some b) (some b) = 0) :
    triplePush (expand m R) collapse = R := by
  have hA := push_arms (expand_swap23 (m := m) h23) collapse
  have hC := push_centers (expand_swap12 (m := m) h12) collapse
  have hone (b c : B) : triplePush (expand m R) collapse none (some b) (some c) =
      R none (some b) (some c) := by
    simp [triplePush,Fintype.sum_sum_type,collapse,ite_and,sum_ite_irrel,
      sum_one_first hm hdiag]
  have htwo (b : B) : triplePush (expand m R) collapse none none (some b) =
      R none none (some b) := by
    simp [triplePush,Fintype.sum_sum_type,collapse,ite_and,sum_ite_irrel,
      sum_two_first hm R]
  funext i j k
  cases i <;> cases j <;> cases k
  · simp [triplePush,Fintype.sum_sum_type,collapse,sum_three hm R]
  · exact htwo _
  · rw [hA,htwo,h23]
  · exact hone _ _
  · rw [hC,hA,htwo,h23,h12]
  · rw [hC,hone,h12]
  · rw [hA,hC,hone,h12,h23]
  · simp [triplePush,Fintype.sum_sum_type,collapse,ite_and,sum_ite_irrel,
      expand_inr h23 h12 hdiag]

#print axioms expand_push
end FractionalCuts
