import TrianglePatternSteps

/-!
# A tour for each triangle pattern

The construction uses one step for each break on a rail.
The tour has the stated upper bound for each metric with the given edge costs.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts RailMixture TSPRealTours

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
  {R : Equiv.Perm (I × Bool)} {r : City I n}
  {x : City I n → City I n → ℝ}
  {f : City I n → City I n → ℕ}

omit [Fintype I] [DecidableEq I] in
private theorem railEnd_cost {c : City I n → City I n → ℝ}
    (hc : ∀ i (s : Fin n), c (i,s.castSucc) (i,s.succ) = 1)
    (e : RailEdge (rails n : I → List (City I n))) :
    c (railEnds (rails n) e).1 (railEnds (rails n) e).2 = 1 := by
  let s : Fin n := ⟨e.2.val, by
    have hs := e.2.isLt
    have he := rails_length n e.1
    omega⟩
  simp only [railEnds, rails, List.get_ofFn]
  exact hc e.1 s

/-- A single tour works for all metrics with rail cost one and cap cost two. -/
theorem TrianglePattern.tour (hn : 0 < n) (hsize : 3 ≤ Fintype.card (City I n))
    (htri : ∀ p, R (R (R p)) = p) (r : City I n)
    {D : Finset I} {A : Finset (I × Bool)} {F : Finset I}
    (h : TrianglePattern R D A F) :
    ∃ l, IsTour r l ∧ ∀ c : City I n → City I n → ℝ,
      (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
      (∀ u v w, c u w ≤ c u v + c v w) →
      (∀ i (s : Fin n), c (i,s.castSucc) (i,s.succ) = 1) →
      (∀ p, c (tip n p) (tip n (R p)) = 2) →
      pathCost c r l r ≤ ((Fintype.card I * (n + 2) + D.card * n + 2 * F.card : ℕ) : ℝ) := by
  letI : Nontrivial (City I n) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨d,hpar,hs,hm,hprice⟩ := triangle_pattern_steps hn h htri
  have hL : ∀ i : I, 2 ≤ (rails n i).length := by
    intro i
    rw [rails_length]
    omega
  obtain ⟨l,hl,hc⟩ := tour_of_steps r (rails_cover n) hL _ _ d
    (pattern_even h htri) hpar hs hm (pattern_connected h htri)
  refine ⟨l,hl,?_⟩
  intro c hsymm hzero htriangle hrail hcap
  apply (hc c hsymm hzero htriangle).trans
  rw [← hprice]
  simp only [railEnd_cost hrail, portCity_rails, hcap, mul_one, ← sum_mul]
  push_cast
  exact le_of_eq (by ring)

#print axioms TrianglePattern.tour

end

end RailBridge.Subdivision
