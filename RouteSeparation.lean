import RailVertices

/-!
# Separation of distinct paths

A change of route has no boundary. A nonempty change in a simple graph uses
three or more complete rails.
-/

namespace RailBridge.Subdivision

open Finset

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

variable {R : Equiv.Perm (I × Bool)}
    (hR : ∀ p, p.1 ≠ (R p).1) (htri : ∀ p, R (R (R p)) = p)

omit [Fintype I] [DecidableEq I] in
include hR htri in
private theorem disjoint_ends (hs : Simple R) {i : I} {p q : I × Bool}
    (h : Same R (i, false) p) (k : Same R (i, true) q) (hp : i ≠ p.1) : p.1 ≠ q.1 := by
  intro he
  have hne : p ≠ q := by
    rintro rfl
    have e := same_fst hR htri (same_trans htri h (same_symm htri k)) rfl
    cases e
  have hq : q = (p.1, !p.2) := by
    refine Prod.ext he.symm ?_
    change q.2 = !p.2
    have h2 : p.2 ≠ q.2 := fun h2 => hne (Prod.ext he h2)
    cases hp' : p.2 <;> cases hq' : q.2 <;> simp_all only [Bool.not_false, Bool.not_true, ne_eq, not_true_eq_false, Bool.true_eq_false, Bool.false_eq_true, not_false_eq_true]
  subst q
  exact hs _ _ hp h k

include hR htri in
theorem distinct_routes {x y : City I n} (hs : Simple R)
    {P Q : Steps I n} (h : Route R x y P) (g : Route R x y Q) (hne : P ≠ Q) :
    3 * n ≤ lengthOf P + lengthOf Q := by
  let W := P + Q
  have hw : Route R x x W := h.add g.symm
  have hex : ∃ i t, W i t ≠ 0 := by
    by_contra! hn
    apply hne
    funext i t
    have he := hn i t
    exact add_right_cancel (he.trans (twice (Q i t)).symm)
  obtain ⟨i, t, hi⟩ := hex
  have hn (b : Bool) : ∃ p, Same R (i, b) p ∧ i ≠ p.1 ∧ W p.1 t ≠ 0 := by
    let q := (i, b)
    have hv := closed_at_vertex htri hw t q
    by_cases h1 : W (R q).1 t = 0
    · have h2 : W (R (R q)).1 t ≠ 0 := by
        intro h2
        rw [h1, h2, add_zero, add_zero] at hv
        exact hi hv
      have h3 := hR (R (R q))
      rw [htri] at h3
      exact ⟨_, .inr (.inr rfl), h3.symm, h2⟩
    · exact ⟨_, .inr (.inl rfl), hR q, h1⟩
  obtain ⟨a, ha, hia, hua⟩ := hn false
  obtain ⟨b, hb, hib, hub⟩ := hn true
  have hab := disjoint_ends hR htri hs ha hb hia
  have hl (j : I) (hj : W j t ≠ 0) : n ≤ uses P j + uses Q j := by
    have hd (s : Fin n) : 1 ≤ (P j s).val + (Q j s).val := by
      have hw' : W j s ≠ 0 := by
        intro hs
        have e := hw.1 j t s
        rw [twice, hs, add_zero] at e
        exact hj e
      have hh := ZMod.val_add_le (P j s) (Q j s)
      exact le_trans (Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero (W j s)).mp hw')) hh
    simpa [sum_add_distrib, uses] using sum_le_sum (s := univ) fun s _ => hd s
  unfold lengthOf
  rw [← sum_add_distrib]
  have he := sum_le_sum_of_subset (f := fun j => uses P j + uses Q j)
    (subset_univ ({i, a.1, b.1} : Finset I))
  simp [hia, hib, hab] at he
  have := hl i hi
  have := hl a.1 hua
  have := hl b.1 hub
  omega

#print axioms distinct_routes

end
end RailBridge.Subdivision
