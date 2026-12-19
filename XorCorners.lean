import ColorRule

/-!
# Local pattern algebra for XOR corners

Two pair patterns and their XOR give three base patterns.
The complement bit gives six equal-weight samples.
The six samples give a corner of the triangle.
-/

namespace CutParityLaw

open Finset

noncomputable section

/-- The combined bit for two binary inputs and a six-sample index. -/
def combineBit (a b : Bool) (x : Fin 3 × Bool) : Bool :=
  (if x.1 = 0 then a else if x.1 = 1 then b else a ^^ b) ^^ x.2

/-- The corner index for the combination of two patterns. -/
def combineCorner (p q : Pattern) : Fin 3 :=
  if p.1 ≠ q.1 then 0 else if p.1 = 1 then 1 else 2

/-- The six-sample pattern from two patterns and their XOR residual. -/
def combine (p q : Pattern) (x : Fin 3 × Bool) : Pattern :=
  (if x.1 = 0 then p.1
    else if x.1 = 1 then q.1
    else if p.1 = q.1 then 3
    else 3 - p.1 - q.1,
   (if x.1 = 0 then p.2
    else if x.1 = 1 then q.2
    else if p.1 = q.1 then p.2 ^^ q.2
    else !(p.2 ^^ q.2)) ^^ x.2)

private theorem baseBit_xor (a b k : Fin 4) (ha : a < 3) (hb : b < 3) :
    (baseBit (if a = b then 3 else 3 - a - b) k ^^ decide (a ≠ b) : Bool) =
      (baseBit a k ^^ baseBit b k : Bool) := by
  decide +revert

private theorem xor_rearrange_same (u v c₁ c₂ d : Bool) :
    ((u ^^ v) ^^ ((c₁ ^^ c₂) ^^ d) : Bool) = (((u ^^ c₁) ^^ (v ^^ c₂)) ^^ d : Bool) := by
  decide +revert

private theorem xor_rearrange_diff (u v c₁ c₂ d : Bool) :
    (((u ^^ v : Bool) ^^ true : Bool) ^^ (!(c₁ ^^ c₂) ^^ d) : Bool) =
      (((u ^^ c₁) ^^ (v ^^ c₂)) ^^ d : Bool) := by
  decide +revert

/-- Each bit of `combine p q x` is equal to `combineBit` on the bits of `p` and `q`. -/
theorem parity_combine (p q : Pattern) (hp : p.1 < 3) (hq : q.1 < 3)
    (x : Fin 3 × Bool) (k : Fin 4) :
    parity (combine p q x) k = combineBit (parity p k) (parity q k) x := by
  rcases x with ⟨i, d⟩
  fin_cases i
  · simp [combine, combineBit, parity, stateBit, Bool.xor_assoc]
  · simp [combine, combineBit, parity, stateBit, Bool.xor_assoc]
  · have hbit := baseBit_xor p.1 q.1 k hp hq
    by_cases h : p.1 = q.1
    · simp only [h, ↓reduceIte, ne_eq, not_true_eq_false, decide_false, Bool.xor_false] at hbit
      simp only [combine, combineBit, parity, stateBit, h, Fin.mk_eq_zero, OfNat.ofNat_ne_zero,
        Fin.mk_eq_one, OfNat.ofNat_ne_one, ↓reduceIte, hbit]
      exact xor_rearrange_same (baseBit q.1 k) (baseBit q.1 k) p.2 q.2 d
    · simp only [h, ↓reduceIte, ne_eq, not_false_eq_true, decide_true] at hbit
      have hbase : baseBit (3 - p.1 - q.1) k = ((baseBit p.1 k ^^ baseBit q.1 k : Bool) ^^ true) := by
        rw [← hbit, Bool.xor_assoc]
        simp
      simp only [combine, combineBit, parity, stateBit, h, Fin.mk_eq_zero, OfNat.ofNat_ne_zero,
        Fin.mk_eq_one, OfNat.ofNat_ne_one, ↓reduceIte, hbase]
      exact xor_rearrange_diff (baseBit p.1 k) (baseBit q.1 k) p.2 q.2 d

private theorem bool_indicator_sum (a s : Fin 4) (c b : Bool) (v : ℝ) :
    (∑ d : Bool, if ((a, c ^^ d) : Pattern) = (s, b) then v else 0) =
      if a = s then v else 0 := by
  by_cases h : a = s
  · subst h
    cases c <;> cases b <;> simp [Fintype.sum_bool]
  · simp [Fintype.sum_bool, h]

private theorem weight_combine (a b s : Fin 4) (ha : a < 3) (hb : b < 3)
    (hne : a = b → a ≠ 2) (c : Bool) :
    (if a = s then (1 / 6 : ℝ) else 0) + (if b = s then (1 / 6 : ℝ) else 0) +
      (if (if a = b then 3 else 3 - a - b) = s then (1 / 6 : ℝ) else 0) =
      corner (if a ≠ b then 0 else if a = 1 then 1 else 2) s c := by
  fin_cases a <;> fin_cases b
  all_goals
    try exact absurd ha (by decide)
    try exact absurd hb (by decide)
    try exact absurd rfl (hne rfl)
  all_goals fin_cases s <;> simp +decide [corner] <;> norm_num

/-- Equal weights on `combine p q` give the distribution `corner (combineCorner p q)`. -/
theorem combine_projects (p q : Pattern) (hp : p.1 < 3) (hq : q.1 < 3)
    (ha : p.1 = q.1 → p.1 ≠ 2) :
    Projects (fun _ : Fin 3 × Bool => (1 / 6 : ℝ)) (combine p q) (corner (combineCorner p q)) := by
  intro s b
  rw [Fintype.sum_prod_type]
  dsimp only [combine]
  simp_rw [bool_indicator_sum]
  rw [Fin.sum_univ_three]
  simpa only [Fin.reduceEq, ↓reduceIte, combineCorner] using
    weight_combine p.1 q.1 s hp hq ha b

#print axioms parity_combine
#print axioms combine_projects

end
end CutParityLaw
