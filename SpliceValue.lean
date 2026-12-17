import SplicePoint

/-!
# Cost of a splice

The edges between the two sides use independent choices at the
two removed vertices. Each choice has total mass two before
normalization.
-/

namespace HalfCuts
open Finset FractionalCuts
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable {x : Option A → Option A → ℝ} {y : Option B → Option B → ℝ}

theorem root_mass (hx : SubtourFeasible x) : ∑ a, x (some a) none = 2 := by
  have h := hx.row_sum none
  rw [Fintype.sum_option,hx.diag_zero,zero_add] at h
  simpa only [hx.symm none] using h

theorem option_value (hx : SubtourFeasible x) (c : Option A → Option A → ℝ)
    (hc : ∀ a, c none (some a) = c (some a) none) :
    objective c x = objective (fun a b => c (some a) (some b))
      (fun a b => x (some a) (some b)) + ∑ a, c (some a) none * x (some a) none := by
  simp only [objective,Fintype.sum_option,hx.diag_zero,hc,hx.symm none,sum_add_distrib]
  ring

omit [DecidableEq A] [DecidableEq B] in
theorem splice_value (c : A ⊕ B → A ⊕ B → ℝ)
    (hc : ∀ a b, c (.inr b) (.inl a) = c (.inl a) (.inr b)) :
    objective c (splice x y) =
      objective (fun a d => c (.inl a) (.inl d)) (fun a d => x (some a) (some d)) +
      objective (fun b d => c (.inr b) (.inr d)) (fun b d => y (some b) (some d)) +
      ∑ b, (∑ a, c (.inl a) (.inr b) * x (some a) none) * (y (some b) none / 2) := by
  have he : (∑ a, ∑ b, c (.inl a) (.inr b) * (x (some a) none * y (some b) none / 2)) =
      ∑ b, ∑ a, c (.inl a) (.inr b) * (x (some a) none * y (some b) none / 2) :=
    sum_comm
  have hf (b : B) : (∑ a, c (.inl a) (.inr b) * x (some a) none) * (y (some b) none / 2) =
      ∑ a, c (.inl a) (.inr b) * (x (some a) none * y (some b) none / 2) := by
    rw [sum_mul]
    exact sum_congr rfl fun a _ => by ring
  simp only [objective,Fintype.sum_sum_type,splice,hc,sum_add_distrib,he,hf]
  ring

omit [DecidableEq A] [DecidableEq B] in
theorem splice_swap (c : A ⊕ B → A ⊕ B → ℝ) :
    objective c (splice x y) =
      objective (fun a b => c (Sum.swap a) (Sum.swap b)) (splice y x) := by
  have h (a b : B ⊕ A) : splice y x a b = splice x y a.swap b.swap := by
    cases a <;> cases b <;> simp [splice,mul_comm]
  let e := Equiv.sumComm B A
  have he : (e : B ⊕ A → A ⊕ B) = Sum.swap := rfl
  unfold objective
  simp only [h,← he]
  congr 1
  conv => lhs; rw [← e.sum_comp]
  exact sum_congr rfl fun a _ => (e.sum_comp _).symm

theorem splice_lower (hx : SubtourFeasible x) (hy : SubtourFeasible y)
    (c : A ⊕ B → A ⊕ B → ℝ) (hc : ∀ a b, c (.inr b) (.inl a) = c (.inl a) (.inr b))
    (w : B → ℝ) (m : ℝ)
    (hl : ∀ b, m+1 ≤
      objective (fun a d => c (.inl a) (.inl d)) (fun a d => x (some a) (some d)) +
      ∑ a, (c (.inl a) (.inr b) + (m/2 - w b)) * x (some a) none)
    (hr : m ≤
      objective (fun b d => c (.inr b) (.inr d)) (fun b d => y (some b) (some d)) +
      ∑ b, w b * y (some b) none) :
    m+1 ≤ objective c (splice x y) := by
  let p := objective (fun a d => c (.inl a) (.inl d)) (fun a d => x (some a) (some d))
  have hu (b : B) (_ : b ∈ univ) :
      (1-p)*(y (some b) none/2) + w b*y (some b) none ≤
      (∑ a, c (.inl a) (.inr b) * x (some a) none) * (y (some b) none / 2) := by
    have hh := hl b
    simp only [add_mul (c _ _),sum_add_distrib,← mul_sum,root_mass hx] at hh
    unfold p
    linarith [mul_le_mul_of_nonneg_right hh (hy.nonneg (some b) none)]
  have hsum := sum_le_sum hu
  rw [sum_add_distrib,← mul_sum,← sum_div,root_mass hy] at hsum
  rw [splice_value c hc]
  unfold p at hsum
  linarith

#print axioms splice_lower
end
end HalfCuts
