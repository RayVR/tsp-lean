import CrossJunction
import JunctionCuts

/-!
# Cut bound for the double junction

Each side of `cross` replaces the two gate edges of `ends`.
Two edges connect port zero to the first new vertex.
Two edges connect port nine to the second new vertex.
If each nonconstant cut of `ends` has four or more edges, then each nonconstant cut of `cross` has four or more edges.
-/

namespace RailJunction

open Finset RailBridge

private def copyColor (f : City → Bool) (b : Bool) (v : V) : Bool :=
  f (liftV b v)

private def offGate (g : V → Bool) : ℕ :=
  ∑ e : E, if isGate e then 0 else jump (g (ends e).1) (g (ends e).2)

private def sideBoundary (f : City → Bool) (b : Bool) : ℕ :=
  offGate (copyColor f b) +
    2 * jump (f (liftV b 0)) (f (Sum.inr false)) +
    2 * jump (f (liftV b 9)) (f (Sum.inr true))

private theorem sum_if_isGate (F : E → ℕ) :
    (∑ e : E, if isGate e then F e else 0) = F (gate false) + F (gate true) := by
  rw [← Finset.sum_filter]
  have hfil : univ.filter (fun e : E => isGate e = true) = {gate false, gate true} := by
    ext e
    simp [isGate]
  rw [hfil, Finset.sum_pair (by decide : gate false ≠ gate true)]

private theorem boundary_ends_eq (g : V → Bool) :
    boundary ends g = offGate g + 2 * jump (g 0) (g 9) := by
  have hsplit : ∀ e : E,
      jump (g (ends e).1) (g (ends e).2) =
        (if isGate e then 0 else jump (g (ends e).1) (g (ends e).2)) +
        (if isGate e then jump (g (ends e).1) (g (ends e).2) else 0) := by
    intro e
    by_cases hg : isGate e = true <;> simp [hg]
  unfold boundary offGate
  rw [Finset.sum_congr rfl (fun e _ => hsplit e), Finset.sum_add_distrib, sum_if_isGate]
  have hf : ends (gate false) = (0, 9) := gate_ends (by decide)
  have ht : ends (gate true) = (0, 9) := gate_ends (by decide)
  simp only [hf, ht]
  omega

private theorem boundary_cross_eq (f : City → Bool) :
    boundary cross f = sideBoundary f false + sideBoundary f true := by
  unfold boundary
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hleft : ∀ b : Bool,
      (∑ e : E, jump (f (cross (Sum.inl (b, e))).1) (f (cross (Sum.inl (b, e))).2)) =
        offGate (copyColor f b) + 2 * jump (f (liftV b 0)) (f (Sum.inr false)) := by
    intro b
    have hpt : ∀ e : E,
        jump (f (cross (Sum.inl (b, e))).1) (f (cross (Sum.inl (b, e))).2) =
          (if isGate e then 0 else jump (copyColor f b (ends e).1) (copyColor f b (ends e).2)) +
          (if isGate e then jump (f (liftV b 0)) (f (Sum.inr false)) else 0) := by
      intro e
      simp only [cross, copyColor]
      by_cases hg : isGate e = true <;> simp [hg]
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, sum_if_isGate]
    unfold offGate
    omega
  have hright : ∀ b : Bool,
      (∑ c : Bool, jump (f (cross (Sum.inr (b, c))).1) (f (cross (Sum.inr (b, c))).2)) =
        2 * jump (f (liftV b 9)) (f (Sum.inr true)) := by
    intro b
    simp only [Fintype.sum_bool, cross]
    omega
  simp_rw [hleft, hright, Fintype.sum_bool]
  unfold sideBoundary
  omega

private theorem bridge_one_diff (a b c x y : Bool) (hab : a ≠ b) :
    1 ≤ jump a x + jump b y + jump c x + jump c y := by
  revert a b c x y hab
  decide

private theorem bridge_both_const (c0 c1 x y : Bool)
    (hnc : ¬ (c0 = c1 ∧ c0 = x ∧ c0 = y)) :
    2 ≤ jump c0 x + jump c0 y + jump c1 x + jump c1 y := by
  revert c0 c1 x y hnc
  decide

private theorem eq_of_not_nonconstant {α : Type*} {g : α → Bool}
    (hg : ¬ PathSubtour.Nonconstant g) (u v : α) : g u = g v := by
  by_contra hne
  exact hg ⟨u, v, hne⟩

private theorem offGate_lower
    {g : V → Bool} (hg : PathSubtour.Nonconstant g) :
    2 ≤ offGate g ∧ (g 0 = g 9 → 4 ≤ offGate g) := by
  have h4 := four_cut g hg
  rw [boundary_ends_eq] at h4
  have hj : jump (g 0) (g 9) ≤ 1 := by
    unfold jump
    split_ifs <;> omega
  constructor
  · omega
  · intro heq
    have hj0 : jump (g 0) (g 9) = 0 := by simp [jump, heq]
    omega

theorem cross_width
    (f : City → Bool) (hf : PathSubtour.Nonconstant f) : 4 ≤ boundary cross f := by
  rw [boundary_cross_eq]
  unfold sideBoundary
  set g0 : V → Bool := copyColor f false
  set g1 : V → Bool := copyColor f true
  set x : Bool := f (Sum.inr false)
  set y : Bool := f (Sum.inr true)
  by_cases h0 : PathSubtour.Nonconstant g0
  · obtain ⟨h02, h04⟩ := offGate_lower h0
    by_cases h1 : PathSubtour.Nonconstant g1
    · obtain ⟨h12, _⟩ := offGate_lower h1
      omega
    · by_cases heq : g0 0 = g0 9
      · have := h04 heq
        omega
      · have hc1 : g1 0 = g1 9 := eq_of_not_nonconstant h1 0 9
        have hbr := bridge_one_diff (g0 0) (g0 9) (g1 0) x y heq
        change 4 ≤ offGate g0 + 2 * jump (g0 0) x + 2 * jump (g0 9) y +
          (offGate g1 + 2 * jump (g1 0) x + 2 * jump (g1 9) y)
        rw [← hc1]
        omega
  · by_cases h1 : PathSubtour.Nonconstant g1
    · obtain ⟨h12, h14⟩ := offGate_lower h1
      by_cases heq : g1 0 = g1 9
      · have := h14 heq
        omega
      · have hc0 : g0 0 = g0 9 := eq_of_not_nonconstant h0 0 9
        have hbr := bridge_one_diff (g1 0) (g1 9) (g0 0) x y heq
        change 4 ≤ offGate g0 + 2 * jump (g0 0) x + 2 * jump (g0 9) y +
          (offGate g1 + 2 * jump (g1 0) x + 2 * jump (g1 9) y)
        rw [← hc0]
        omega
    · have hc0 : ∀ v : V, g0 v = g0 0 := fun v => eq_of_not_nonconstant h0 v 0
      have hc1 : ∀ v : V, g1 v = g1 0 := fun v => eq_of_not_nonconstant h1 v 0
      have hnc : ¬ (g0 0 = g1 0 ∧ g0 0 = x ∧ g0 0 = y) := by
        rintro ⟨h01, h0x, h0y⟩
        have hconst : ∀ u : City, f u = g0 0 := by
          rintro (⟨false | true, v⟩ | false | true)
          · exact hc0 v
          · exact (hc1 v).trans h01.symm
          · exact h0x.symm
          · exact h0y.symm
        rcases hf with ⟨u, v, huv⟩
        exact huv ((hconst u).trans (hconst v).symm)
      have hbr := bridge_both_const (g0 0) (g1 0) x y hnc
      change 4 ≤ offGate g0 + 2 * jump (g0 0) x + 2 * jump (g0 9) y +
        (offGate g1 + 2 * jump (g1 0) x + 2 * jump (g1 9) y)
      rw [hc0 9, hc1 9]
      omega

#print axioms cross_width

end RailJunction
