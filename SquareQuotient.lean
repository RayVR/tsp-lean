import SquareSeparation

/-!
# Cuts on the quotient of square rows

Contract each positive edge that is a side of no square. Contract one pair of opposite edges on each square.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
variable {v : I × Bool × Bool → V} {x : V → V → ℝ}

/-- A positive edge that is a side of no square. -/
def Link (v : I × Bool × Bool → V) (x : V → V → ℝ) (u w : V) : Prop :=
  1 ≤ x u w ∨ 0 < x u w ∧ ∀ i p, ¬ ((u = v (i,p) ∧ w = v (i,next p)) ∨
      (w = v (i,p) ∧ u = v (i,next p)))

omit [Fintype I] [DecidableEq I] in
theorem Point.link_unit (h : Point v x) {u w : V} (he : Link v x u w) : 1 ≤ x u w := by
  rcases he with hh | ⟨hp,he⟩
  · exact hh
  by_contra! hl
  obtain ⟨i,p,hp' | hp'⟩ := h.support u w hp hl
  · exact he i p (.inl hp')
  · exact he i p (.inr ⟨hp'.2,hp'.1⟩)

omit [Fintype I] [DecidableEq I] in
theorem Frame.other (h : Frame v x) {u w : V} (hl : Link v x u w) :
    0 < x u w ∧ ∀ i p, ¬ ((u = v (i,p) ∧ w = v (i,next p)) ∨
      (w = v (i,p) ∧ u = v (i,next p))) := by
  rcases hl with hu | hp
  · refine ⟨by linarith,?_⟩
    rintro i p (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rw [h.half] at hu
      norm_num at hu
    rw [h.feasible.symm,h.half] at hu
    norm_num at hu
  exact hp

/-- A cut is constant on all other positive edges and on each chosen row. -/
def Rows (v : I × Bool × Bool → V) (x : V → V → ℝ)
    (a : I → Bool) (f : V → Bool) : Prop :=
  (∀ u w, Link v x u w → f u = f w) ∧
    ∀ i p q, axis (a i) p = axis (a i) q → view v f i p = view v f i q

private def squareCost (v : I × Bool × Bool → V) (c : V → V → ℝ) (a b : V) : ℝ :=
  ∑ i, ∑ p, c (v (i, p)) (v (i, next p)) *
    edgeInd (v (i, p)) (v (i, next p)) a b

private theorem next_ne (p : Bool × Bool) : next p ≠ p := by
  cases p with
  | mk a b => cases a <;> cases b <;> decide

omit [DecidableEq I] in
private theorem squareCost_square (h : Frame v x) (c : V → V → ℝ)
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
private theorem squareCost_term (h : Frame v x) {f : V → Bool}
    (hf : ∀ u w, Link v x u w → f u = f w) (u w : V) :
    fee f u w * x u w = squareCost v (fee f) u w * x u w := by
  by_cases hz : x u w = 0
  · simp [hz]
  have hpos : 0 < x u w := lt_of_le_of_ne (h.feasible.nonneg u w) (Ne.symm hz)
  by_cases hl : Link v x u w
  · rw [squareCost_zero _ _ _ (h.other hl).2]
    simp [fee,hf u w hl]
  have he : ∃ i p, (u = v (i,p) ∧ w = v (i,next p)) ∨ (w = v (i,p) ∧ u = v (i,next p)) := by
    by_contra hn
    exact hl (.inr ⟨hpos,fun i p hp => hn ⟨i,p,hp⟩⟩)
  obtain ⟨i,p,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := he
  · rw [squareCost_square h]
  rw [squareCost_symm,squareCost_square h,fee_symm]

omit [DecidableEq I] in
private theorem objective_squareCost (h : Frame v x) (c : V → V → ℝ)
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

omit [DecidableEq I] in
theorem Frame.price_of_links (h : Frame v x) {f : V → Bool}
    (hf : ∀ u w, Link v x u w → f u = f w) :
    price x f = ∑ i, share (view v f i) := by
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
  simp only [part_fee]

omit [DecidableEq I] in theorem Frame.row_price (h : Frame v x) {a : I → Bool} {f : V → Bool}
    (hf : Rows v x a f) :
    price x f = ((univ.filter fun i =>
      view v f i (false, false) ≠ view v f i (true, true)).card : ℝ) := by
  classical
  rw [h.price_of_links hf.1]
  simp only [row_share (a := a _) (view v f _) (hf.2 _)]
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

omit [Fintype I] in theorem Frame.link_of_pair (h : Frame v x) {i j : I} {d e : Bool} {f : V → Bool}
    (hij : i ≠ j) (hf : price x f = 2)
    (hi : Along (view v f i) d) (hj : Along (view v f j) e)
    (u w : V) (hw : Link v x u w) : f u = f w := by
  obtain ⟨hw,ho⟩ := h.other hw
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
    apply ho k p
    rcases hedge with he | he
    · exact .inl ⟨he.1.symm,he.2.symm⟩
    · exact .inr ⟨he.1.symm,he.2.symm⟩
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

#print axioms Frame.price_of_links
#print axioms Frame.row_price
#print axioms Frame.link_of_pair

end
end SquareAxes
