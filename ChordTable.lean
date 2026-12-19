import ChordCover

/-!
# Insertion of a unit chord at a fractional corner

Replace the path a-m-b with a-p-m-q-b. The two new cities p and q are the ends of the unit chord.
Each initial edge keeps its multiplicity at its new position.
-/

namespace ChordLift

open Finset

noncomputable section

variable {V R : Type} [DecidableEq V]

/-- The two neighbors have distinct labels and differ from the center. -/
structure Corner (m a b : V) : Prop where
  ma : m ≠ a
  mb : m ≠ b
  ab : a ≠ b

/-- The last three arguments are the values on m-p, m-q and p-q. -/
def expand [Zero R] (m a b : V) (w : V → V → R) (l r t : R) :
    V ⊕ Bool → V ⊕ Bool → R
  | .inl u, .inl v =>
    if (u = m ∧ (v = a ∨ v = b)) ∨ (v = m ∧ (u = a ∨ u = b)) then 0 else w u v
  | .inl u, .inr d =>
    if u = m then (if d then r else l) else if u = (if d then b else a) then w u m else 0
  | .inr d, .inl u =>
    if u = m then (if d then r else l) else if u = (if d then b else a) then w m u else 0
  | .inr d, .inr e => if d = e then 0 else t

variable {m a b : V} {w : V → V → R} {l r t : R}

theorem expand_symm [Zero R] (h : ∀ i j, w i j = w j i) (u v : V ⊕ Bool) :
    expand m a b w l r t u v = expand m a b w l r t v u := by
  cases u <;> cases v <;> simp only [expand]
  · rw [h]
    simp only [or_comm]
  · rw [h]
  · rw [h]
  · simp only [eq_comm]

theorem expand_zero [Zero R] (h : ∀ i, w i i = 0) (u : V ⊕ Bool) :
    expand m a b w l r t u u = 0 := by
  cases u <;> simp [expand,h]

variable [Fintype V] [AddCommMonoid R] (h : Corner m a b)

include h in
theorem Corner.row_tip (w : V → V → R) (l r t : R) (d : Bool) :
    (∑ u, expand m a b w l r t (.inr d) u) =
      w m (if d then b else a) + (if d then r else l) + t := by
  rw [Fintype.sum_sum_type,Fintype.sum_bool]
  have hn : m ≠ (if d then b else a) := by split <;> first | exact h.ma | exact h.mb
  have he (u : V) : expand m a b w l r t (.inr d) (.inl u) =
      (if u = (if d then b else a) then w m u else 0) +
      if u = m then (if d then r else l) else 0 := by
    by_cases hu : u = m
    · simp [expand,hu,hn]
    simp [expand,hu]
  simp only [he,sum_add_distrib]
  cases d <;> simp [expand]

include h in
theorem Corner.row_center (w : V → V → R) (l r t : R) :
    (∑ u, expand m a b w l r t (.inl m) u) + (w m a + w m b) =
      (∑ u, w m u) + (l + r) := by
  rw [Fintype.sum_sum_type,Fintype.sum_bool]
  have he (u : V) : expand m a b w l r t (.inl m) (.inl u) +
      ((if u = a then w m u else 0) + (if u = b then w m u else 0)) = w m u := by
    by_cases ha : u = a
    · simp [expand,ha,h.ab]
    by_cases hb : u = b <;> simp [expand,hb,ha,h.ma,h.mb,h.ab.symm]
  have hs := sum_congr (s₁ := univ) rfl (fun u _ => he u)
  simp only [sum_add_distrib] at hs
  simp at hs
  rw [← hs]
  simp only [expand,if_true,if_false,Bool.false_eq_true]
  simp only [add_assoc,add_comm,add_left_comm]

include h in
theorem Corner.row_other (w : V → V → R) (l r t : R) {v : V} (hv : v ≠ m) :
    (∑ u, expand m a b w l r t (.inl v) u) = ∑ u, w v u := by
  rw [Fintype.sum_sum_type,Fintype.sum_bool]
  have he (u : V) : expand m a b w l r t (.inl v) (.inl u) +
      (if u = m then expand m a b w l r t (.inl v) (.inr true) +
        expand m a b w l r t (.inl v) (.inr false) else 0) = w v u := by
    by_cases hu : u = m
    · by_cases ha : v = a
      · simp [expand,hu,ha,h.ma.symm,h.ab]
      by_cases hb : v = b <;> simp [expand,hu,hv,ha,hb,h.mb.symm,h.ab.symm]
    simp [expand,hu,hv]
  simpa only [sum_add_distrib,sum_ite_eq',mem_univ,if_true] using
    (sum_congr (s₁ := univ) rfl (fun u _ => he u))

#print axioms Corner.row_tip
#print axioms Corner.row_center
#print axioms Corner.row_other

end
end ChordLift
