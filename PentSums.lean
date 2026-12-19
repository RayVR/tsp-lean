import PentPath

/-!
# Symmetry, parity, and edge bounds for the pentagon path

The symmetric path table is zero except on four sides of the pentagon.
Each pentagon vertex has an even total degree, and each pentagon side obeys the two-thirds bound.
-/

namespace SquareAxes.Pent
open Finset FractionalCuts TourCertificate
variable {V : Type} [DecidableEq V] {p : Fin 5 → V} {D : V ⊕ Fin 4 → Bool}

private lemma edgeUse_diag {a b : V} (hab : a ≠ b) (u : V) :
    edgeUse a b u u = 0 := by
  have h1 : ¬(u = a ∧ u = b) := fun ⟨h1, h2⟩ => hab (h1.symm.trans h2)
  have h2 : ¬(u = b ∧ u = a) := fun ⟨h1, h2⟩ => hab (h2.symm.trans h1)
  simp [edgeUse, h1, h2]

private lemma edgeUse_off {a b u w : V}
    (h : ¬((u = a ∧ w = b) ∨ (u = b ∧ w = a))) :
    edgeUse a b u w = 0 := by
  have h1 : ¬(u = a ∧ w = b) := fun h1 => h (Or.inl h1)
  have h2 : ¬(u = b ∧ w = a) := fun h2 => h (Or.inr h2)
  simp [edgeUse, h1, h2]

private lemma path_edge (hi : Function.Injective p) (D : V ⊕ Fin 4 → Bool) (a b : Fin 5) :
    path p D (p a) (p b) =
      bit (!D (.inl (p 0))) * edgeUse (0 : Fin 5) 1 a b +
      bit (!D (.inr 0)) * edgeUse (1 : Fin 5) 2 a b +
      bit (!D (.inr 3)) * edgeUse (2 : Fin 5) 3 a b +
      bit (!D (.inl (p 4))) * edgeUse (3 : Fin 5) 4 a b := by
  simp only [path, edgeUse, hi.eq_iff]

private lemma path_side (hi : Function.Injective p) (D : V ⊕ Fin 4 → Bool) (i : Fin 5) :
    path p D (p i) (p (i + 1)) =
      ![bit (!D (.inl (p 0))), bit (!D (.inr 0)),
        bit (!D (.inr 3)), bit (!D (.inl (p 4))), 0] i := by
  rw [path_edge hi]
  fin_cases i
  · change _ * 1 + _ * 0 + _ * 0 + _ * 0 = _; simp
  · change _ * 0 + _ * 1 + _ * 0 + _ * 0 = _; simp
  · change _ * 0 + _ * 0 + _ * 1 + _ * 0 = _; simp
  · change _ * 0 + _ * 0 + _ * 0 + _ * 1 = _; simp
  · change _ * 0 + _ * 0 + _ * 0 + _ * 0 = 0; simp

private lemma bit_not (b : Bool) : bit (!b) + bit b = 1 := by
  cases b <;> rfl

private lemma not_sum_bound {J : Type} [Fintype J] (f : J → Bool)
    (hf : 3 * (∑ j, bit (f j)) = Fintype.card J) :
    3 * (∑ z : J × Bool, bit (!f z.1)) ≤ 2 * Fintype.card (J × Bool) := by
  have hsum : (∑ j, bit (!f j)) + (∑ j, bit (f j)) = Fintype.card J := by
    rw [← sum_add_distrib]
    simp [bit_not]
  have hprod : (∑ z : J × Bool, bit (!f z.1)) = 2 * ∑ j, bit (!f j) := by
    rw [Fintype.sum_prod_type]
    simp [sum_add_distrib, two_mul]
  have hcard : Fintype.card (J × Bool) = 2 * Fintype.card J := by
    rw [Fintype.card_prod, Fintype.card_bool, mul_comm]
  omega

theorem path_symm (p : Fin 5 → V) (D : V ⊕ Fin 4 → Bool) (u w : V) :
    path p D u w = path p D w u := by
  simp only [path, edgeUse_symm]

theorem path_zero (hi : Function.Injective p) (D : V ⊕ Fin 4 → Bool) (u : V) :
    path p D u u = 0 := by
  have h01 : p 0 ≠ p 1 := hi.ne (by decide)
  have h12 : p 1 ≠ p 2 := hi.ne (by decide)
  have h23 : p 2 ≠ p 3 := hi.ne (by decide)
  have h34 : p 3 ≠ p 4 := hi.ne (by decide)
  simp only [path, edgeUse_diag h01, edgeUse_diag h12, edgeUse_diag h23,
    edgeUse_diag h34, mul_zero, add_zero]

theorem path_off {u w : V} (he : ∀ i, ¬((u = p i ∧ w = p (i+1)) ∨ (u = p (i+1) ∧ w = p i)))
    (D : V ⊕ Fin 4 → Bool) : path p D u w = 0 := by
  have h0 : ¬((u = p 0 ∧ w = p 1) ∨ (u = p 1 ∧ w = p 0)) := he 0
  have h1 : ¬((u = p 1 ∧ w = p 2) ∨ (u = p 2 ∧ w = p 1)) := he 1
  have h2 : ¬((u = p 2 ∧ w = p 3) ∨ (u = p 3 ∧ w = p 2)) := he 2
  have h3 : ¬((u = p 3 ∧ w = p 4) ∨ (u = p 4 ∧ w = p 3)) := he 3
  simp only [path, edgeUse_off h0, edgeUse_off h1, edgeUse_off h2, edgeUse_off h3,
    mul_zero, add_zero]

theorem Local.path_even [Fintype V] (h : Local p D) (hi : Function.Injective p) (i : Fin 5) :
    Even ((∑ w, path p D (p i) w) + (1 + bit (D (.inl (p i))))) := by
  have hsum :
      (∑ w, path p D (p i) w) =
        bit (!D (.inl (p 0))) * ((if i = 0 then 1 else 0) + (if i = 1 then 1 else 0)) +
        bit (!D (.inr 0)) * ((if i = 1 then 1 else 0) + (if i = 2 then 1 else 0)) +
        bit (!D (.inr 3)) * ((if i = 2 then 1 else 0) + (if i = 3 then 1 else 0)) +
        bit (!D (.inl (p 4))) * ((if i = 3 then 1 else 0) + (if i = 4 then 1 else 0)) := by
    simp only [path, sum_add_distrib, ← mul_sum, sum_edgeUse, hi.eq_iff]
  rw [hsum, Nat.even_iff]
  have hn0 := bit_not (D (.inl (p 0)))
  have hnu0 := bit_not (D (.inr 0))
  have hnu3 := bit_not (D (.inr 3))
  have hn4 := bit_not (D (.inl (p 4)))
  have hl := h.left
  have hm := h.mid
  have hr := h.right
  rw [← h.fst, h.snd] at hm
  fin_cases i
  · change (_ * 1 + _ * 0 + _ * 0 + _ * 0 + (1 + bit (D (.inl (p 0))))) % 2 = 0; omega
  · change (_ * 1 + _ * 1 + _ * 0 + _ * 0 + (1 + bit (D (.inl (p 1))))) % 2 = 0; omega
  · change (_ * 0 + _ * 1 + _ * 1 + _ * 0 + (1 + bit (D (.inl (p 2))))) % 2 = 0; omega
  · change (_ * 0 + _ * 0 + _ * 1 + _ * 1 + (1 + bit (D (.inl (p 3))))) % 2 = 0; omega
  · change (_ * 0 + _ * 0 + _ * 0 + _ * 1 + (1 + bit (D (.inl (p 4))))) % 2 = 0; omega

theorem path_bound {J : Type} [Fintype J] (hi : Function.Injective p)
    (E : J → V ⊕ Fin 4 → Bool)
    (freq : ∀ u, 3 * (∑ j, bit (E j u)) = Fintype.card J)
    (i : Fin 5) :
    3 * (∑ z : J × Bool, path p (E z.1) (p i) (p (i+1))) ≤ 2 * Fintype.card (J × Bool) := by
  simp_rw [path_side hi]
  fin_cases i
  · exact not_sum_bound (fun j => E j (.inl (p 0))) (freq (.inl (p 0)))
  · exact not_sum_bound (fun j => E j (.inr 0)) (freq (.inr 0))
  · exact not_sum_bound (fun j => E j (.inr 3)) (freq (.inr 3))
  · exact not_sum_bound (fun j => E j (.inl (p 4))) (freq (.inl (p 4)))
  · simp

#print axioms path_symm
#print axioms path_zero
#print axioms path_off
#print axioms Local.path_even
#print axioms path_bound

end SquareAxes.Pent
