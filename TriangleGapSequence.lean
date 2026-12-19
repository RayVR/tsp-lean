import TrianglePatternMinimum
import TriangleMetricOptimum

/-!
# The dependence of the exact triangle gap on rail length

An integer concave sequence gives the correction to the linear lower bound.
For long rails it is constant, with value two times the minimum connector count.
-/

namespace RailBridge.Subdivision

open Finset FractionalCuts RailMixture TSPRealTours

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The correction is monotone. At each positive length it is zero
if and only if some perfect matching has a connected complement. -/
theorem triangle_gap_sequence (R : Equiv.Perm (I × Bool))
    (hR : ∀ p, p.1 ≠ (R p).1) (htri : ∀ p, R (R (R p)) = p)
    (h2 : ∀ f : I × Bool → Bool, PathSubtour.Nonconstant f →
      (∀ p, f p = f (R p)) →
      2 ≤ (univ.filter fun i => f (i,false) ≠ f (i,true)).card)
    {d : ℕ} (hd : Fintype.card I = 3 * d) (hd0 : 0 < d) :
    ∃ (t : ℕ) (e : ℕ → ℕ), t ≤ d - 1 ∧
      (t = 0 ↔ ∃ D, Matching R D ∧
        ∀ g : I × Bool → Bool, (∀ p, g p = g (R p)) →
          (∀ i, i ∉ D → g (i,false) = g (i,true)) → ∀ p q, g p = g q) ∧
      Monotone e ∧
      (∀ n, e n + e (n + 2) ≤ 2 * e (n + 1)) ∧
      (∀ n, min n (2 * t) ≤ e n ∧ e n ≤ 2 * t) ∧
      ∀ (n : ℕ), 0 < n → ∀ r : City I n,
      ∃ (x c : City I n → City I n → ℝ) (l : List (City I n)),
        SubtourFeasible x ∧ Value r R x ∧
        (∀ u, c u u = 0) ∧ (∀ u v, c u v = c v u) ∧
        (∀ u v, u ≠ v → 0 < c u v) ∧ (∀ u v w, c u w ≤ c u v + c v w) ∧
        (∀ i (s : Fin n), c (i,s.castSucc) (i,s.succ) = 1) ∧
        (∀ p, c (tip n p) (tip n (R p)) = 2) ∧
        objective c x = 3 * (d : ℝ) * (n + 2) ∧
        (∀ y, SubtourFeasible y → objective c x ≤ objective c y) ∧
        IsTour r l ∧ pathCost c r l r = d * (4 * (n : ℝ) + 6) + e n ∧
        ∀ a L, IsTour a L → pathCost c r l r ≤ pathCost c a L a := by
  classical
  obtain ⟨D,A,F,hD,hP,hF,hmin,hlo⟩ := triangle_pattern_minimum R hR h2 htri d hd hd0
  have hcard : D.card = d := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    (hD.card.trans hd)
  have hex (n : ℕ) : ∃ b : ℕ, ∃ D' A' F', TrianglePattern R D' A' F' ∧
      D'.card * n + 2 * F'.card = b := ⟨_,D,A,F,hP,rfl⟩
  let W (n : ℕ) := Nat.find (hex n)
  let e (n : ℕ) := W n - d * n
  have lower (n) : d * n + min n (2 * F.card) ≤ W n := by
    obtain ⟨D',A',F',h',he⟩ := Nat.find_spec (hex n)
    exact le_trans (hlo n D' A' F' h') he.le
  have hw (n) : W n = d * n + e n := by
    have h := lower n
    dsimp only [e]
    omega
  have hu (n D' A' F') (h' : TrianglePattern R D' A' F') :
      W n ≤ D'.card * n + 2 * F'.card :=
    Nat.find_min' (hex n) ⟨D',A',F',h',rfl⟩
  refine ⟨F.card,e,hF,?_,?_,?_,?_,?_⟩
  · rw [← zero_pattern_iff_connected_complement]
    constructor
    · intro he
      exact ⟨D,A,hD,card_eq_zero.mp he ▸ hP⟩
    rintro ⟨D',A',hD',hP'⟩
    exact Nat.eq_zero_of_le_zero (hmin D' A' _ hD' hP')
  · apply monotone_nat_of_le_succ
    intro n
    obtain ⟨D',A',F',h',he⟩ := Nat.find_spec (hex (n + 1))
    have hs : d ≤ D'.card := by
      have h := (matching_criterion (R := R) (D := D') (fun p => by
        rcases h'.hits p with h | h <;> omega)).1
      omega
    have hb := hu n _ _ _ h'
    change _ = W (n + 1) at he
    rw [hw] at hb
    rw [hw, Nat.mul_succ, Nat.mul_succ] at he
    omega
  · intro n
    obtain ⟨D',A',F',h',he⟩ := Nat.find_spec (hex (n + 1))
    have ha := hu n _ _ _ h'
    have hb := hu (n + 2) _ _ _ h'
    change _ = W (n + 1) at he
    rw [hw] at ha hb he
    simp only [Nat.mul_add, Nat.mul_one, Nat.mul_two] at hb he
    omega
  · intro n
    have ha := lower n
    have hb := hu n _ _ _ hP
    rw [hw] at ha hb
    rw [hcard] at hb
    omega
  intro n hn r
  letI : Nonempty I := ⟨r.1⟩
  have h4 := (triangle_cut_iff R hR htri).mp h2
  obtain ⟨x,hx,hv⟩ := uniform_rail_point hn r R hR h4
  have hsize : 3 ≤ Fintype.card (City I n) := by
    rw [Fintype.card_prod, Fintype.card_fin, hd]
    nlinarith
  obtain ⟨c,hz,hs,hp,ht,hr,hc,hcx,hopt,D',A',F',l,hpat,hlow,hl,hprice,hbest⟩ :=
    triangle_pattern_optimum hn hsize hR htri h2 hx hv
  rw [hd, Nat.cast_mul, Nat.cast_ofNat] at hcx
  refine ⟨x,c,l,hx,hv,hz,hs,hp,ht,hr,hc,hcx,hopt,hl,?_,hbest⟩
  have hvalue : D'.card * n + 2 * F'.card = W n := by
    apply le_antisymm _ (hu n _ _ _ hpat)
    obtain ⟨D'',A'',F'',h'',he⟩ := Nat.find_spec (hex n)
    exact le_trans (hlow _ _ _ h'') he.le
  rw [hprice,hcx,hvalue,hw]
  push_cast
  ring

#print axioms triangle_gap_sequence

end RailBridge.Subdivision
