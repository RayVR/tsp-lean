import SquareAxes

/-!
# Changes between opposite square edges

The parameter moves weight between the two pairs of opposite square edges.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

private def change (t : I → ℝ) (i : I) (p : Bool × Bool) : ℝ :=
  if p.1 ≠ p.2 then t i / 2 else -(t i / 2)

/-- Move weight between the two pairs of opposite edges in each square. -/
def adjust (v : I × Bool × Bool → V) (x : V → V → ℝ) (t : I → ℝ) (a b : V) : ℝ :=
  x a b + ∑ i, ∑ p, change t i p * edgeInd (v (i, p)) (v (i, next p)) a b

private theorem next_ne (p : Bool × Bool) : next p ≠ p := by
  cases p with
  | mk a b => cases a <;> cases b <;> decide

private theorem weighted_crosses (t : ℝ) (c : Bool × Bool → Bool) :
    (∑ p, (if p.1 ≠ p.2 then t / 2 else -(t / 2)) *
      (if c p ≠ c (next p) then (1 : ℝ) else 0)) =
      t * (((crosses c false : ℝ) - crosses c true) / 2) := by
  classical
  simp only [crosses, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, Fintype.sum_prod_type, Fintype.sum_bool]
  generalize h00 : c (false, false) = c00
  generalize h01 : c (false, true) = c01
  generalize h10 : c (true, false) = c10
  generalize h11 : c (true, true) = c11
  cases c00 <;> cases c01 <;> cases c10 <;> cases c11 <;>
    norm_num [next, axis, h00, h01, h10, h11] <;> ring

private theorem price_edge (f : V → Bool) (a b : V) :
    objective (fun u w => if f u ≠ f w then 1 else 0) (edgeInd a b) =
      if f a ≠ f b then 1 else 0 := by
  rw [objective_edgeInd (fun u w => by simp only [ne_comm (a := f u)])]

omit [DecidableEq I] in
private theorem objective_adjust (c : V → V → ℝ) (v : I × Bool × Bool → V)
    (x : V → V → ℝ) (t : I → ℝ) :
    objective c (adjust v x t) = objective c x +
      ∑ i, ∑ p, change t i p * objective c (edgeInd (v (i, p)) (v (i, next p))) := by
  classical
  unfold adjust
  rw [CutObjectives.objective_comm, CutObjectives.objective_add,
    CutObjectives.objective_comm x, CutObjectives.objective_sum]
  apply congrArg (objective c x + ·)
  refine sum_congr rfl fun i _ => ?_
  rw [CutObjectives.objective_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [CutObjectives.objective_mul, CutObjectives.objective_comm]

omit [DecidableEq I] in theorem adjust_price {v : I × Bool × Bool → V} {x : V → V → ℝ}
    (t : I → ℝ) (f : V → Bool) :
    price (adjust v x t) f = price x f +
      ∑ i, t i * (((crosses (view v f i) false : ℝ) -
        crosses (view v f i) true) / 2) := by
  classical
  unfold price
  rw [objective_adjust]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← weighted_crosses (t i) (view v f i)]
  apply Finset.sum_congr rfl
  intro p _
  change change t i p * objective (fun u w => if f u ≠ f w then 1 else 0)
      (edgeInd (v (i, p)) (v (i, next p))) = _
  rw [price_edge]
  rfl

omit [DecidableEq I] in
private theorem edge_at_square {v : I × Bool × Bool → V} {x : V → V → ℝ}
    (h : Frame v x) (t : I → ℝ) (i : I) (p : Bool × Bool) :
    (∑ j, ∑ q, change t j q *
      edgeInd (v (j, q)) (v (j, next q)) (v (i, p)) (v (i, next p))) =
      change t i p := by
  classical
  rw [sum_eq_single i]
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, edgeInd,
      h.injective.eq_iff, Prod.mk.injEq]
    cases p with
    | mk p₁ p₂ => cases p₁ <;> cases p₂ <;> norm_num [change, next]
  · intro j _ hji
    apply sum_eq_zero
    intro q _
    have hij : i ≠ j := Ne.symm hji
    simp [edgeInd, h.injective.eq_iff, hij]
  · simp

omit [DecidableEq I] in theorem adjust_half {v : I × Bool × Bool → V} {x : V → V → ℝ}
    (h : Frame v x) (t : I → ℝ) (i : I) (p : Bool × Bool) :
    adjust v x t (v (i, p)) (v (i, next p)) =
      1 / 2 + (if p.1 ≠ p.2 then t i / 2 else -(t i / 2)) := by
  rw [adjust, h.half, edge_at_square h]
  rfl

omit [DecidableEq I] [Fintype V] in theorem adjust_other {v : I × Bool × Bool → V} {x : V → V → ℝ}
    (t : I → ℝ) (a b : V)
    (hab : ∀ i p, ¬ ((a = v (i, p) ∧ b = v (i, next p)) ∨
      (b = v (i, p) ∧ a = v (i, next p)))) :
    adjust v x t a b = x a b := by
  classical
  unfold adjust
  suffices (∑ i, ∑ p, change t i p * edgeInd (v (i, p)) (v (i, next p)) a b) = 0 by
    rw [this, add_zero]
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro p _
  have h₁ : ¬ (a = v (i, p) ∧ b = v (i, next p)) :=
    fun hp => hab i p (Or.inl hp)
  have h₂ : ¬ (a = v (i, next p) ∧ b = v (i, p)) :=
    fun hp => hab i p (Or.inr ⟨hp.2, hp.1⟩)
  simp [edgeInd, h₁, h₂]

omit [DecidableEq I] in
theorem adjust_symm {v : I × Bool × Bool → V} {x : V → V → ℝ}
    (h : Frame v x) (t : I → ℝ) (a b : V) :
    adjust v x t a b = adjust v x t b a := by
  unfold adjust
  rw [h.feasible.symm a b]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro p _
  rw [edgeInd_symm]

omit [DecidableEq I] in
private theorem adjust_diag {v : I × Bool × Bool → V} {x : V → V → ℝ}
    (h : Frame v x) (t : I → ℝ) (a : V) : adjust v x t a a = 0 := by
  unfold adjust
  rw [h.feasible.diag_zero]
  simp only [zero_add]
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro p _
  rw [mul_eq_zero]
  right
  exact edgeInd_diag_zero (h.injective.ne (by
    intro e
    exact next_ne p (congrArg Prod.snd e).symm)) a

omit [Fintype I] [DecidableEq I] in
private theorem square_row_zero {v : I × Bool × Bool → V} {x : V → V → ℝ}
    (h : Frame v x) (t : I → ℝ) (i : I) (a : V) :
    (∑ p, change t i p * ∑ b, edgeInd (v (i, p)) (v (i, next p)) a b) = 0 := by
  classical
  by_cases ha : ∃ q, a = v (i, q)
  · obtain ⟨q, rfl⟩ := ha
    simp only [sum_edgeInd, h.injective.eq_iff, Prod.mk.injEq]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    cases q with
    | mk q₁ q₂ => cases q₁ <;> cases q₂ <;> norm_num [change, next]
  · have hne (p : Bool × Bool) : a ≠ v (i, p) := fun e => ha ⟨p, e⟩
    simp [sum_edgeInd, hne]

omit [DecidableEq I] in
private theorem adjust_row {v : I × Bool × Bool → V} {x : V → V → ℝ}
    (h : Frame v x) (t : I → ℝ) (a : V) :
    (∑ b, adjust v x t a b) = ∑ b, x a b := by
  classical
  unfold adjust
  simp only [sum_add_distrib, Finset.sum_mul, ← Finset.mul_sum]
  suffices (∑ b, ∑ i, ∑ p, change t i p *
      edgeInd (v (i, p)) (v (i, next p)) a b) = 0 by rw [this, add_zero]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  rw [sum_comm]
  simpa only [Finset.mul_sum] using square_row_zero h t i a

omit [DecidableEq I] in
private theorem adjust_nonneg {v : I × Bool × Bool → V} {x : V → V → ℝ}
    (h : Frame v x) (t : I → ℝ) (ht : ∀ i, |t i| ≤ 1) (a b : V) :
    0 ≤ adjust v x t a b := by
  classical
  by_cases he : ∃ i p, (a = v (i, p) ∧ b = v (i, next p)) ∨
      (b = v (i, p) ∧ a = v (i, next p))
  · obtain ⟨i, p, hp | hp⟩ := he
    · rcases hp with ⟨rfl, rfl⟩
      rw [adjust_half h]
      split_ifs <;> have := abs_le.mp (ht i) <;> linarith
    · rcases hp with ⟨rfl, rfl⟩
      rw [adjust_symm h, adjust_half h]
      split_ifs <;> have := abs_le.mp (ht i) <;> linarith
  · rw [adjust_other t a b]
    · exact h.feasible.nonneg a b
    · simpa only [not_exists] using he

omit [DecidableEq I] in theorem adjust_feasible {v : I × Bool × Bool → V} {x : V → V → ℝ}
    (h : Frame v x) (t : I → ℝ) (ht : ∀ i, |t i| ≤ 1)
    (hc : ∀ f : V → Bool, PathSubtour.Nonconstant f → 2 ≤ price (adjust v x t) f) :
    SubtourFeasible (adjust v x t) := by
  refine ⟨adjust_symm h t, adjust_diag h t, adjust_nonneg h t ht, ?_, ?_⟩
  · intro a
    rw [degree, cutWeight, crossWeight, sum_singleton]
    calc
      (∑ v_1 ∈ {a}ᶜ, adjust v x t a v_1) = ∑ b, adjust v x t a b := by
        rw [← add_sum_erase univ (adjust v x t a) (mem_univ a), adjust_diag h, zero_add]
        congr 1
        ext b
        simp [eq_comm]
      _ = ∑ b, x a b := adjust_row h t a
      _ = 2 := h.feasible.row_sum a
  · intro U hU hUne
    let f : V → Bool := fun a => decide (a ∈ U)
    have hnon : PathSubtour.Nonconstant f := by
      obtain ⟨a, ha⟩ := hU
      have hcomp : ∃ b, b ∉ U := by
        by_contra hn
        push_neg at hn
        exact hUne (eq_univ_of_forall hn)
      obtain ⟨b, hb⟩ := hcomp
      exact ⟨a, b, by simp [f, ha, hb]⟩
    have hp := hc f hnon
    rw [price] at hp
    change 2 ≤ objective (CutObjectives.delta U) (adjust v x t) at hp
    rwa [CutObjectives.objective_delta (adjust_symm h t) U] at hp

#print axioms adjust_price
#print axioms adjust_feasible
#print axioms adjust_half
#print axioms adjust_other

end
end SquareAxes
