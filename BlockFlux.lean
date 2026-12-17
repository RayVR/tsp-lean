import Mathlib.Tactic

namespace DirectedGap

/-- The path has capacities `a`, boundary colors `s` and `t`, and inner colors `x`. -/
def pathFlux {r : ℕ} (a : Fin (r+1) → ℕ) (s t : ℤ) (x : Fin r → ℤ) : ℤ :=
  ∑ j, (a j : ℤ) * ((Fin.cons s x : Fin (r+1) → ℤ) j - (Fin.snoc x t : Fin (r+1) → ℤ) j)

lemma pathFlux_eq {r : ℕ} (a : Fin (r+1) → ℕ) (s t : ℤ) (x : Fin r → ℤ) :
    pathFlux a s t x =
      (a 0 : ℤ) * s - (a (Fin.last r) : ℤ) * t -
        ∑ i : Fin r, ((a i.castSucc : ℤ) - a i.succ) * x i := by
  unfold pathFlux
  have hsub :
      (∑ j : Fin (r+1), (a j : ℤ) * ((Fin.cons s x : Fin (r+1) → ℤ) j - (Fin.snoc x t : Fin (r+1) → ℤ) j)) =
        (∑ j : Fin (r+1), (a j : ℤ) * (Fin.cons s x : Fin (r+1) → ℤ) j) -
          ∑ j : Fin (r+1), (a j : ℤ) * (Fin.snoc x t : Fin (r+1) → ℤ) j := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hsub, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last]
  have hdiff :
      (∑ i : Fin r, (a i.succ : ℤ) * x i) - (∑ i : Fin r, (a i.castSucc : ℤ) * x i) =
        - ∑ i : Fin r, ((a i.castSucc : ℤ) - a i.succ) * x i := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  linarith

/-- The path flux difference and child terms equal `C * (s - t)` when `a j - b j = C`. -/
theorem path_flux {r : ℕ} (a b : Fin (r+1) → ℕ) (C : ℤ)
    (hc : ∀ j, (a j : ℤ) - b j = C)
    (s t : ℤ) (x y : Fin r → ℤ) :
    pathFlux a s t x - pathFlux b s t y +
      (∑ i, ((a i.castSucc : ℤ) - a i.succ) * (x i - y i)) = C * (s - t) := by
  rw [pathFlux_eq a s t x, pathFlux_eq b s t y]
  have hstep : ∀ i : Fin r, (b i.castSucc : ℤ) - b i.succ = (a i.castSucc : ℤ) - a i.succ := by
    intro i
    have h1 := hc i.castSucc
    have h2 := hc i.succ
    linarith
  have hsum :
      (∑ i : Fin r, ((b i.castSucc : ℤ) - b i.succ) * y i) -
        (∑ i : Fin r, ((a i.castSucc : ℤ) - a i.succ) * x i) +
        (∑ i : Fin r, ((a i.castSucc : ℤ) - a i.succ) * (x i - y i)) = 0 := by
    simp only [hstep]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    ring
  linear_combination s * hc 0 - t * hc (Fin.last r) + hsum

lemma circleFlux_eq {r : ℕ} [NeZero r] (a : Fin r → ℕ) (x : Fin r → ℤ) :
    (∑ j : Fin r, (a j : ℤ) * (x j - x (j + 1))) =
      - ∑ i : Fin r, ((a (i - 1) : ℤ) - a i) * x i := by
  have hsub :
      (∑ j : Fin r, (a j : ℤ) * (x j - x (j + 1))) =
        (∑ j : Fin r, (a j : ℤ) * x j) - ∑ j : Fin r, (a j : ℤ) * x (j + 1) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have hshift :
      (∑ j : Fin r, (a j : ℤ) * x (j + 1)) = ∑ i : Fin r, (a (i - 1) : ℤ) * x i := by
    refine Fintype.sum_equiv (Equiv.addRight (1 : Fin r)) _ _ fun j => ?_
    simp
  rw [hsub, hshift, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The cycle flux difference and child terms equal `0` when `a j - b j = C`. -/
theorem circle_flux {r : ℕ} [NeZero r] (a b : Fin r → ℕ) (C : ℤ)
    (hc : ∀ j, (a j : ℤ) - b j = C) (x y : Fin r → ℤ) :
    (∑ j, (a j : ℤ) * (x j - x (j+1))) - (∑ j, (b j : ℤ) * (y j - y (j+1))) +
      (∑ i, ((a (i-1) : ℤ) - a i) * (x i - y i)) = 0 := by
  rw [circleFlux_eq a x, circleFlux_eq b y]
  have hstep : ∀ i : Fin r, (b (i - 1) : ℤ) - b i = (a (i - 1) : ℤ) - a i := by
    intro i
    have h1 := hc (i - 1)
    have h2 := hc i
    linarith
  simp only [hstep, sub_neg_eq_add]
  rw [neg_add_eq_sub, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  ring

#print axioms path_flux
#print axioms circle_flux

end DirectedGap
