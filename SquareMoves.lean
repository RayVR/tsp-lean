import SquarePartners

/-!
# The size of a change on a cut

A change to a pair of opposite sides affects a cut only along an axis.
For two partner squares, move in opposite directions relative to the axes of their common cut.
-/

namespace SquareAxes

open Finset FractionalCuts

noncomputable section

def sign (d : Bool) : ℝ := if d then -1 else 1

def shift (c : Bool × Bool → Bool) : ℝ :=
  ((crosses c false : ℝ) - crosses c true) / 2

theorem Along.shift_eq {c : Bool × Bool → Bool} {d : Bool}
    (h : Along c d) : shift c = sign d := by
  obtain ⟨r, hr⟩ := h
  have he : c = fun p => axis d p ^^ r := funext hr
  rw [he]
  have hn : ∀ d r : Bool,
      crosses (fun p => axis d p ^^ r) d = 2 ∧
      crosses (fun p => axis d p ^^ r) (!d) = 0 := by decide
  have h₀ : crosses (fun p => axis false p ^^ r) true = 0 := (hn false r).2
  have h₁ : crosses (fun p => axis true p ^^ r) false = 0 := (hn true r).2
  cases d <;> norm_num [shift, sign,(hn false r).1,(hn true r).1,h₀,h₁]

theorem shift_cases (c : Bool × Bool → Bool) :
    shift c = 0 ∨ ∃ d, Along c d := by
  have hh : ∀ a b d e : Bool,
      let u := fun p : Bool × Bool => if p.1 then if p.2 then a else b else if p.2 then d else e
      crosses u false = crosses u true ∨ ∃ i t, ∀ p, u p = (axis i p ^^ t) := by decide
  have he : c = fun p : Bool × Bool =>
      if p.1 then if p.2 then c (true,true) else c (true,false)
      else if p.2 then c (false,true) else c (false,false) := by
    funext p
    rcases p with ⟨_ | _, _ | _⟩ <;> rfl
  rw [he]
  rcases hh (c (true,true)) (c (true,false)) (c (false,true)) (c (false,false)) with h | h
  · left
    simp only [shift, h, sub_self, zero_div]
  · exact Or.inr h

theorem shift_bound (c : Bool × Bool → Bool) : |shift c| ≤ 1 := by
  rcases shift_cases c with h | ⟨d,hd⟩
  · simp [h]
  · cases d <;> simp [hd.shift_eq,sign]

variable {I V : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
    {v : I × Bool × Bool → V} {x : V → V → ℝ}

/-- A change of two units requires a cut of weight four or more. -/
theorem Frame.opposed (h : Frame v x) {i j : I} {d e : Bool} {f : V → Bool}
    (hp : Pair v x i j d e) (hf : price x f < 4)
    (hi : shift (view v f i) ≠ 0) (hj : shift (view v f j) ≠ 0) :
    sign d * shift (view v f i) = sign e * shift (view v f j) := by
  obtain ⟨a,ha⟩ := (shift_cases _).resolve_left hi
  obtain ⟨b,hb⟩ := (shift_cases _).resolve_left hj
  by_cases had : a = d
  · subst a
    by_cases hbe : b = e
    · subst b
      cases d <;> cases e <;> simp [ha.shift_eq,hb.shift_eq,sign]
    have he : b = !e := by cases b <;> cases e <;> simp_all
    subst b
    exact (not_le_of_gt hf (h.change_one_axis hp.swap hb ha)).elim
  have hna : a = !d := by cases a <;> cases d <;> simp_all
  subst a
  by_cases hbe : b = e
  · subst b
    exact (not_le_of_gt hf (h.change_one_axis hp ha hb)).elim
  have hnb : b = !e := by cases b <;> cases e <;> simp_all
  subst b
  cases d <;> cases e <;> simp [ha.shift_eq,hb.shift_eq,sign]

#print axioms Frame.opposed

end
end SquareAxes
