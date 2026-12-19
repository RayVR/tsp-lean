import SquareSeparation

/-!
# Cuts on the quotient of square rows

Unit edges contract before each square contracts along one selected axis.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
variable {v : I × Bool × Bool → V} {x : V → V → ℝ}

/-- A cut is constant on unit edges and on one row direction in each square. -/
def Rows (v : I × Bool × Bool → V) (x : V → V → ℝ)
    (a : I → Bool) (f : V → Bool) : Prop :=
  (∀ u w, 1 ≤ x u w → f u = f w) ∧
    ∀ i p q, axis (a i) p = axis (a i) q → view v f i p = view v f i q

private def squareCost (v : I × Bool × Bool → V) (c : V → V → ℝ) (a b : V) : ℝ :=
  ∑ i, ∑ p, c (v (i, p)) (v (i, next p)) *
    edgeInd (v (i, p)) (v (i, next p)) a b

private theorem next_ne (p : Bool × Bool) : next p ≠ p := by
  cases p with
  | mk a b => cases a <;> cases b <;> decide

omit [DecidableEq I] in
private theorem squareCost_square (h : Point v x) (c : V → V → ℝ)
    (i : I) (p : Bool × Bool) :
    squareCost v c (v (i, p)) (v (i, next p)) =
      c (v (i, p)) (v (i, next p)) := by
  classical
  unfold squareCost
  rw [sum_eq_single i]
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, edgeInd,
      h.injective.eq_iff, Prod.mk.injEq]
    cases p with
    | mk p₁ p₂ => cases p₁ <;> cases p₂ <;> norm_num [next]
  · intro j _ hji
    apply sum_eq_zero
    intro q _
    have hij : i ≠ j := Ne.symm hji
    simp [edgeInd, h.injective.eq_iff, hij]
  · simp

omit [DecidableEq I] [Fintype V] in
private theorem squareCost_zero (c : V → V → ℝ) (a b : V)
    (hab : ∀ i p, ¬ ((a = v (i, p) ∧ b = v (i, next p)) ∨
      (b = v (i, p) ∧ a = v (i, next p)))) : squareCost v c a b = 0 := by
  classical
  unfold squareCost
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro p _
  have h₁ : ¬ (a = v (i, p) ∧ b = v (i, next p)) :=
    fun hp => hab i p (Or.inl hp)
  have h₂ : ¬ (a = v (i, next p) ∧ b = v (i, p)) :=
    fun hp => hab i p (Or.inr ⟨hp.2, hp.1⟩)
  simp [edgeInd, h₁, h₂]

omit [DecidableEq I] [Fintype V] in
private theorem squareCost_symm (c : V → V → ℝ) (a b : V) :
    squareCost v c a b = squareCost v c b a := by
  unfold squareCost
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro p _
  rw [edgeInd_symm]

omit [DecidableEq I] in
private theorem squareCost_term (h : Point v x) {a : I → Bool} {f : V → Bool}
    (hf : Rows v x a f) (u w : V) :
    fee f u w * x u w = squareCost v (fee f) u w * x u w := by
  by_cases hz : x u w = 0
  · simp [hz]
  have hpos : 0 < x u w := lt_of_le_of_ne (h.feasible.nonneg u w) (Ne.symm hz)
  by_cases hu : 1 ≤ x u w
  · have hsame := hf.1 u w hu
    have hnone : ∀ i p, ¬ ((u = v (i, p) ∧ w = v (i, next p)) ∨
        (w = v (i, p) ∧ u = v (i, next p))) := by
      intro i p hp
      rcases hp with hp | hp
      · rcases hp with ⟨rfl, rfl⟩
        rw [h.half] at hu
        norm_num at hu
      · rcases hp with ⟨rfl, rfl⟩
        rw [h.feasible.symm, h.half] at hu
        norm_num at hu
    rw [squareCost_zero _ _ _ hnone]
    simp [fee, hsame]
  · have hlt : x u w < 1 := lt_of_not_ge hu
    obtain ⟨i, p, hp | hp⟩ := h.support u w hpos hlt
    · rcases hp with ⟨rfl, rfl⟩
      rw [squareCost_square h]
    · rcases hp with ⟨rfl, rfl⟩
      rw [squareCost_symm, squareCost_square h]
      rw [fee_symm]

omit [DecidableEq I] in
private theorem objective_squareCost (h : Point v x) (c : V → V → ℝ)
    : objective (squareCost v c) x = ∑ i, part v c i := by
  classical
  unfold squareCost
  rw [CutObjectives.objective_sum x univ]
  apply sum_congr rfl
  intro i _
  rw [CutObjectives.objective_sum x univ]
  simp only [CutObjectives.objective_mul, CutObjectives.objective_edge_value h.feasible.symm,
    h.half, part]
  rw [← Finset.sum_mul]
  ring

private def quad (a b c d : Bool) : Bool × Bool → Bool
  | (false, false) => a
  | (false, true) => b
  | (true, false) => c
  | (true, true) => d

private theorem row_share (a : Bool) (c : Bool × Bool → Bool)
    (h : ∀ p q, axis a p = axis a q → c p = c q) :
    share c = if c (false, false) ≠ c (true, true) then 1 else 0 := by
  generalize hc00 : c (false, false) = c00
  generalize hc01 : c (false, true) = c01
  generalize hc10 : c (true, false) = c10
  generalize hc11 : c (true, true) = c11
  have hc : c = quad c00 c01 c10 c11 := by
    funext p
    rcases p with ⟨p₁, p₂⟩
    cases p₁ <;> cases p₂ <;> simp [quad, hc00, hc01, hc10, hc11]
  rw [hc] at h ⊢
  cases a <;> cases c00 <;> cases c01 <;> cases c10 <;> cases c11 <;>
    norm_num [share, Fintype.sum_prod_type, Fintype.sum_bool, fee, next, axis, quad] at h ⊢

omit [DecidableEq I] in theorem Point.row_price (h : Point v x) {a : I → Bool} {f : V → Bool}
    (hf : Rows v x a f) :
    price x f = ((univ.filter fun i =>
      view v f i (false, false) ≠ view v f i (true, true)).card : ℝ) := by
  classical
  have heq : objective (fee f) x = objective (squareCost v (fee f)) x := by
    unfold objective
    congr 1
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro w _
    exact squareCost_term h hf u w
  rw [show price x f = objective (fee f) x from rfl, heq,
    objective_squareCost h _]
  simp only [part_fee, row_share (a := a _) (view v f _) (hf.2 _)]
  rw [Finset.card_filter, Nat.cast_sum]
  simp

private def removeEdge (f : V → Bool) (u w a b : V) : ℝ :=
  fee f a b - edgeInd u w a b

omit [Fintype V] in
private theorem removeEdge_symm (f : V → Bool) (u w a b : V) :
    removeEdge f u w a b = removeEdge f u w b a := by
  unfold removeEdge
  rw [fee_symm, edgeInd_symm]

omit [Fintype V] in
private theorem removeEdge_nonneg {f : V → Bool} {u w : V} (huw : u ≠ w)
    (hcross : f u ≠ f w) (a b : V) : 0 ≤ removeEdge f u w a b := by
  unfold removeEdge
  by_cases h₁ : a = u ∧ b = w
  · rcases h₁ with ⟨rfl, rfl⟩
    norm_num [edgeInd, fee, hcross, huw]
  · by_cases h₂ : a = w ∧ b = u
    · rcases h₂ with ⟨rfl, rfl⟩
      norm_num [edgeInd, fee, Ne.symm hcross, huw]
    · have hz : edgeInd u w a b = 0 := by simp [edgeInd, h₁, h₂]
      rw [hz, sub_zero]
      exact fee_nonneg f a b

omit [Fintype I] in theorem Point.unit_of_pair (h : Point v x) {i j : I} {d e : Bool} {f : V → Bool}
    (hij : i ≠ j) (hf : price x f = 2)
    (hi : Along (view v f i) d) (hj : Along (view v f j) e)
    (u w : V) (hw : 1 ≤ x u w) : f u = f w := by
  by_contra hcross
  have huw : u ≠ w := fun huw => hcross (congrArg f huw)
  have hnot (k : I) (p : Bool × Bool) :
      edgeInd u w (v (k, p)) (v (k, next p)) = 0 := by
    by_contra hn
    have hedge : (v (k, p) = u ∧ v (k, next p) = w) ∨
        (v (k, p) = w ∧ v (k, next p) = u) := by
      unfold edgeInd at hn
      by_cases h₁ : v (k, p) = u ∧ v (k, next p) = w
      · exact Or.inl h₁
      · by_cases h₂ : v (k, p) = w ∧ v (k, next p) = u
        · exact Or.inr h₂
        · simp [h₁, h₂] at hn
    rcases hedge with hedge | hedge
    · rcases hedge with ⟨rfl, rfl⟩
      rw [h.half] at hw
      norm_num at hw
    · rcases hedge with ⟨rfl, rfl⟩
      rw [h.feasible.symm, h.half] at hw
      norm_num at hw
  have hpart (k : I) : part v (removeEdge f u w) k = part v (fee f) k := by
    unfold part removeEdge
    simp only [sum_sub_distrib, hnot, sub_zero]
  have hpi : part v (removeEdge f u w) i = 1 := by
    rw [hpart, part_fee, hi.share_eq]
  have hpj : part v (removeEdge f u w) j = 1 := by
    rw [hpart, part_fee, hj.share_eq]
  have hl := h.squares_le {i, j} (removeEdge f u w)
    (removeEdge_symm f u w) (removeEdge_nonneg huw hcross)
  rw [sum_pair hij, hpi, hpj] at hl
  have hobj : objective (removeEdge f u w) x = price x f - x u w := by
    unfold removeEdge price
    rw [show (fun a b => fee f a b - edgeInd u w a b) =
      fun a b => fee f a b + (-1) * edgeInd u w a b by funext a b; ring]
    rw [CutObjectives.objective_add, CutObjectives.objective_mul,
      CutObjectives.objective_edge_value h.feasible.symm]
    unfold fee
    ring
  rw [hobj, hf] at hl
  linarith

#print axioms Point.row_price
#print axioms Point.unit_of_pair

end
end SquareAxes
