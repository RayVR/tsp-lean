import RailPrices

/-!
# The three rails at a vertex

A test on one cap adds the bits of its three incident rails.
A closed walk thus has an even number of odd rails at each vertex.
-/

namespace RailBridge.Subdivision

open Finset

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

def Same (R : Equiv.Perm (I × Bool)) (p q : I × Bool) : Prop :=
  p = q ∨ R p = q ∨ R (R p) = q

def Simple (R : Equiv.Perm (I × Bool)) : Prop :=
  ∀ p q : I × Bool, p.1 ≠ q.1 → Same R p q → ¬Same R (p.1, !p.2) (q.1, !q.2)

def Hits (R : Equiv.Perm (I × Bool)) (D : Finset I) (p : I × Bool) : ℕ :=
  (if p.1 ∈ D then 1 else 0) + (if (R p).1 ∈ D then 1 else 0) +
    (if (R (R p)).1 ∈ D then 1 else 0)

def Matching (R : Equiv.Perm (I × Bool)) (D : Finset I) : Prop :=
  ∀ p, Hits R D p = 1

private def star (R : Equiv.Perm (I × Bool)) (p q : I × Bool) : ZMod 2 :=
  (if p = q then 1 else 0) + (if R p = q then 1 else 0) + (if R (R p) = q then 1 else 0)

variable {R : Equiv.Perm (I × Bool)} {p q : I × Bool}
    (hR : ∀ p, p.1 ≠ (R p).1) (htri : ∀ p, R (R (R p)) = p)

omit [Fintype I] [DecidableEq I] in
include htri in
theorem same_symm (h : Same R p q) : Same R q p := by
  rcases h with h | h | h <;> subst q
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (htri p))
  · exact Or.inr (Or.inl (htri p))

omit [Fintype I] [DecidableEq I] in
include htri in
theorem same_trans {t : I × Bool} (h : Same R p q) (k : Same R q t) : Same R p t := by
  rcases h with h | h | h <;> subst q <;> rcases k with k | k | k <;> subst t <;>
    simp [Same, htri]

omit [Fintype I] [DecidableEq I] in
include hR htri in
theorem same_fst (h : Same R p q) (he : p.1 = q.1) : p = q := by
  rcases h with h | h | h
  · exact h
  · subst q
    exact False.elim (hR p he)
  · subst q
    exact False.elim (hR (R (R p)) (by rw [htri]; exact he.symm))

omit [Fintype I] in
include htri in
private theorem star_eq (p q : I × Bool) : star R p q = star R p (R q) := by
  have h : p = R q ↔ R (R p) = q := by
    rw [← R.injective.eq_iff (a := R (R p)), htri]
  simp only [star, h, R.injective.eq_iff]
  ac_rfl

omit [Fintype I] in
private theorem star_zero (h : ¬ Same R p q) : star R p q = 0 := by
  simp [Same] at h
  simp [star, h.1, h.2.1, h.2.2]

private theorem star_sum (p : I × Bool) (f : I → ZMod 2) :
    (∑ i, f i * (star R p (i, false) + star R p (i, true))) =
        f p.1 + f (R p).1 + f (R (R p)).1 := by
  have he (q : I × Bool) :
      (∑ t : I × Bool, f t.1 * if q = t then 1 else 0) = f q.1 := by
    simp [mul_ite]
  have ha : (∑ i, f i * (star R p (i, false) + star R p (i, true))) =
      ∑ t : I × Bool, f t.1 * star R p t := by
    rw [Fintype.sum_prod_type]
    simp [Fintype.sum_bool, mul_add, add_comm]
  rw [ha]
  simp only [star, mul_add, sum_add_distrib, he]

include htri in
private theorem route_at_vertex {x y : City I n} {P : Steps I n} (h : Route R x y P)
    (s : I → Fin n) (p : I × Bool) :
    P p.1 (s p.1) + P (R p).1 (s (R p).1) + P (R (R p)).1 (s (R (R p)).1) =
      star R p (endOf s x) + star R p (endOf s y) := by
  rw [← star_sum (R := R) p (fun i => P i (s i))]
  exact h.2 s _ (star_eq htri p)

include htri in
theorem closed_at_vertex {x : City I n} {P : Steps I n} (h : Route R x x P)
    (a : Fin n) (p : I × Bool) :
    P p.1 a + P (R p).1 a + P (R (R p)).1 a = 0 := by
  exact (route_at_vertex htri h (fun _ => a) p).trans (twice _)

omit [Fintype I] in
theorem Matching.eq_of_same {D : Finset I} (hd : Matching R D)
    (h : Same R p q) (hp : p.1 ∈ D) (hq : q.1 ∈ D) : p.1 = q.1 := by
  have hm := hd p
  unfold Hits at hm
  rcases h with h | h | h <;> subst q
  · rfl
  all_goals simp [hp, hq] at hm <;> omega

include hR htri in
/-- If each unmatched rail has a missing step, the path uses at most one matched rail. -/
theorem one_matched_rail {D : Finset I} (hd : Matching R D) {x y : City I n}
    {P : Steps I n} (h : Route R x y P) (s : I → Fin n)
    (hm : ∀ i, i ∉ D → P i (s i) = 0) (hp : ∀ i ∈ D, P i (s i) = 0 → uses P i = 0) :
    (D.filter fun i => uses P i ≠ 0).card ≤ 1 := by
  have ha (p : I × Bool) (hi : p.1 ∈ D) (hu : uses P p.1 ≠ 0) :
      Same R p (endOf s x) ∨ Same R p (endOf s y) := by
    by_contra! hn
    have h1 : (R p).1 ∉ D := fun he => hR p (Matching.eq_of_same hd (.inr (.inl rfl)) hi he)
    have h2 : (R (R p)).1 ∉ D := by
      intro he
      have ht := hR (R (R p))
      rw [htri] at ht
      exact ht (Matching.eq_of_same hd (.inr (.inr rfl)) hi he).symm
    have hh := route_at_vertex htri h s p
    rw [hm _ h1, hm _ h2, star_zero hn.1, star_zero hn.2, add_zero, add_zero, add_zero] at hh
    exact hu (hp _ hi hh)
  have hb (i) (hi : i ∈ D) (hu : uses P i ≠ 0) :
      ∃ p, p.1 = i ∧ Same R p (endOf s x) := by
    rcases ha (i, false) hi hu with h1 | h1
    · exact ⟨_, rfl, h1⟩
    rcases ha (i, true) hi hu with h2 | h2
    · exact ⟨_, rfl, h2⟩
    have he := same_fst hR htri (same_trans htri h1 (same_symm htri h2)) rfl
    cases he
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi, hu⟩ := mem_filter.mp hi
  obtain ⟨hj, hv⟩ := mem_filter.mp hj
  obtain ⟨p, rfl, h1⟩ := hb i hi hu
  obtain ⟨q, rfl, h2⟩ := hb j hj hv
  exact Matching.eq_of_same hd (same_trans htri h1 (same_symm htri h2)) hi hj

#print axioms one_matched_rail
#print axioms closed_at_vertex

end
end RailBridge.Subdivision
