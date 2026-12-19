import SquarePorts

namespace RailBridge

theorem digon_bits {V : Type} [Fintype V] [DecidableEq V]
    (a : Equiv.Perm (V × Bool)) (t : V × Bool → Bool)
    (ha : ∀ p, p.1 ≠ (a p).1) (h2 : ∀ p, a (a p) = p)
    (r : V × Bool) :
    ∃ D q : V × Bool → Bool,
      (∀ p, D p ≠ D (a p)) ∧
      (∀ p, q p ≠ q (twin p)) ∧
      (∀ p, q p = D (sidePort a t p true).1 ∨
        q (a p) = D (sidePort a t (a p) true).1) ∧
      q r ≠ D (sidePort a t r true).1 := by
  classical
  letI : LinearOrder (V × Bool) :=
    LinearOrder.lift' (Fintype.equivFin (V × Bool))
      (Fintype.equivFin (V × Bool)).injective
  have har : a r ≠ r := fun h => ha r (congrArg Prod.fst h).symm
  have hra : r ≠ a r := Ne.symm har
  have har1 : (a r).1 ≠ r.1 := (ha r).symm
  have side_fst (p : V × Bool) :
      (sidePort a t p true).1 = if t p then a p else p := by
    cases h : t p <;> simp [sidePort, h, h2]
  let c : V → Bool := fun i =>
    if i = r.1 then r.2
    else if i = (a r).1 then (a r).2 ^^ t r ^^ t (a r)
    else false
  let q : V × Bool → Bool := fun p => p.2 ^^ c p.1
  let base : V × Bool → Bool := fun p => q p ^^ t p
  let D : V × Bool → Bool := fun p =>
    if p = r then !base r
    else if p = a r then base r
    else if p < a p then base p
    else !base (a p)
  refine ⟨D, q, ?_, ?_, ?_, ?_⟩
  · intro p
    by_cases hpr : p = r
    · subst p
      simp [D, har, hra]
    by_cases hpa : p = a r
    · subst p
      simp [D, har, h2, hra]
    have hapr : a p ≠ r := by
      intro h
      have : p = a r := by simpa [h2] using congrArg a h
      exact hpa this
    have hapa : a p ≠ a r := by
      intro h
      exact hpr (a.injective h)
    have hne : a p ≠ p := fun h => ha p (congrArg Prod.fst h).symm
    by_cases hlt : p < a p
    · have hnlt : ¬ a p < p := not_lt_of_ge (le_of_lt hlt)
      simp [D, hpr, hpa, hapr, hapa, hlt, h2, hnlt]
    · have halt : a p < p := lt_of_le_of_ne (not_lt.mp hlt) hne
      simp [D, hpr, hpa, hapr, hapa, hlt, h2, halt]
  · rintro ⟨i, b⟩
    simp [q, c, twin]
  · intro p
    by_cases hpr : p = r
    · subst p
      right
      rw [side_fst]
      cases htr : t r <;> cases hta : t (a r) <;>
        simp [htr, hta, h2, D, q, c, base, ha r, har1, har, hra]
    by_cases hpa : p = a r
    · subst p
      left
      rw [side_fst]
      cases htr : t r <;> cases hta : t (a r) <;>
        simp [htr, hta, h2, D, q, c, base, ha r, har1, har, hra]
    have hapr : a p ≠ r := by
      intro h
      have : p = a r := by simpa [h2] using congrArg a h
      exact hpa this
    have hapa : a p ≠ a r := by
      intro h
      exact hpr (a.injective h)
    have hne : a p ≠ p := fun h => ha p (congrArg Prod.fst h).symm
    by_cases hlt : p < a p
    · left
      have hnlt : ¬ a p < p := not_lt_of_ge (le_of_lt hlt)
      rw [side_fst]
      cases htp : t p <;>
        simp [htp, h2, D, hpr, hpa, hapr, hapa, hlt, hnlt, base]
    · right
      have halt : a p < p := lt_of_le_of_ne (not_lt.mp hlt) hne
      rw [side_fst]
      cases htp : t (a p)
      · simp [htp, h2, D, hpr, hpa, hapr, hapa, halt, base]
      · simp only [if_pos rfl, h2]
        change q (a p) = D p
        simp [D, hpr, hpa, hlt, htp, base]
  · rw [side_fst]
    cases htr : t r <;> simp [htr, h2, D, q, c, base, ha r, har1, har, hra]

#print axioms digon_bits

end RailBridge
