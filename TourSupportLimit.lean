import FixedMetrics
import MatchingLimit
import TriangleCoverTours

/-!
# A bound on the number of tours for arbitrary rail lengths

The same support bound applies to arbitrarily long expansions and to perfect matchings with equal edge probabilities.
Different lengths can have different tours and weights.
-/

namespace RailBridge.Subdivision

open Finset

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

open FractionalCuts

def Balanced (R : Equiv.Perm (I × Bool)) (J : Type) [Fintype J] : Prop :=
  ∃ (D : J → Finset I) (w : J → ℝ),
    (∀ j, Matching R (D j)) ∧ (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
      ∀ i, (∑ j, w j * if i ∈ D j then 1 else 0) = 1 / 3

variable {R : Equiv.Perm (I × Bool)}
    (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : I × Bool => g p.1 ≠ g (R p).1).card)
    (htri : ∀ p, R (R (R p)) = p) (hs : Simple R)

variable {J : Type} [Fintype J]

include hR h4 htri in
theorem Balanced.tours (h : Balanced R J) (hn : 1 ≤ n) {r : City I n}
    {x : City I n → City I n → ℝ} (hv : Value r R x) :
    ∃ (l : J → List (City I n)) (w : J → ℝ), Fixed r x l w := by
  obtain ⟨D, w, hd, hw, hw1, hb⟩ := h
  have hL (i : I) : 2 ≤ (rails n i).length := by simp; omega
  haveI : Nonempty I := ⟨r.1⟩
  haveI : Nontrivial (Fin (n + 1)) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  obtain ⟨l, hl, he⟩ := triangle_weighted_tours r (rails n) (rails_cover n) hL R hR h4 htri
    w hw hw1 D hd hb
  refine ⟨l, w, hl, hw, hw1, ?_⟩
  intro c hc hz ht
  rw [hv c hc]
  exact he c hc hz ht

/-- One sufficiently long expansion determines the support bound.
The constant depends only on the index set of the tours. -/
theorem support_threshold (J : Type) [Fintype J] :
    ∃ C : ℕ, ∀ {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] {n : ℕ}
      (R : Equiv.Perm (I × Bool)),
      (∀ p, p.1 ≠ (R p).1) →
      (∀ g : I → Bool, PathSubtour.Nonconstant g →
        4 ≤ (univ.filter fun p : I × Bool => g p.1 ≠ g (R p).1).card) →
      (∀ p, R (R (R p)) = p) → Simple R →
      ∀ {r : V} {x : V → V → ℝ} {l : J → List V} {w : J → ℝ},
      RailProjection n R x → C * (Fintype.card I + 1) ≤ n → Fixed r x l w → Balanced R J := by
  obtain ⟨ε, hε, hδ⟩ := uniform_matching_threshold J
  obtain ⟨C, hC⟩ := exists_nat_gt (8 / (3 * ε) + 8)
  refine ⟨C, ?_⟩
  intro I V _ _ _ n R hR h4 htri hs r x l w hp hn hf
  have hc : 8 ≤ C := by
    exact_mod_cast (show (8 : ℝ) ≤ C by linarith [show (0 : ℝ) < 8 / (3 * ε) by positivity])
  have hn' : 8 * Fintype.card I + 4 ≤ n := by
    have := Nat.mul_le_mul_right (Fintype.card I + 1) hc
    omega
  obtain ⟨D, hd, hu⟩ := Fixed.matchings hR h4 htri hs hf hp hn'
  refine ⟨D, ?_⟩
  obtain ⟨w', hw', hsum, hb⟩ := hδ I R D w hd hf.2.1 hf.2.2.1 (by
    intro i
    have hnR : (C : ℝ) * (Fintype.card I + 1 : ℝ) ≤ n := by exact_mod_cast hn
    have hsize : (2 : ℝ) < n := by exact_mod_cast (show 2 < n by omega)
    have hdv : 8 / (3 * ε) < (C : ℝ) - 2 := by linarith
    rw [div_lt_iff₀ (by positivity)] at hdv
    have hbound : ((C : ℝ) - 2) * (Fintype.card I + 1 : ℝ) ≤ n - 2 := by
      linarith only [hnR, Nat.cast_nonneg (α := ℝ) (Fintype.card I)]
    have hmul := mul_le_mul_of_nonneg_right hbound (show 0 ≤ 3 * ε by positivity)
    have hδ' := mul_lt_mul_of_pos_right hdv (show (0 : ℝ) < Fintype.card I + 1 by positivity)
    apply le_of_mul_le_mul_left _ (show 0 < 3 * ((n : ℝ) - 2) by linarith)
    linarith only [hu i, hmul, hδ'])
  exact ⟨w', hd, hw', hsum, hb⟩

#print axioms support_threshold

include hR h4 htri hs in
theorem bounded_support_iff [Nonempty I] (J : Type) [Fintype J] :
    (∀ N : ℕ, ∃ n ≥ N, ∃ (r : City I n) (x : City I n → City I n → ℝ)
      (l : J → List (City I n)) (w : J → ℝ), SubtourFeasible x ∧ Value r R x ∧ Fixed r x l w) ↔
      Balanced R J := by
  constructor
  · intro h
    obtain ⟨C, hC⟩ := support_threshold J
    obtain ⟨n, hn, r, x, l, w, _, hv, hf⟩ := h (C * (Fintype.card I + 1))
    exact hC R hR h4 htri hs hv.projection hn hf
  · intro h N
    let n := N + 2
    let r : City I n := (Classical.arbitrary I, 0)
    obtain ⟨x, hx, hv⟩ := uniform_rail_point (by dsimp [n]; omega) r R hR h4
    obtain ⟨l, w, hf⟩ := Balanced.tours hR h4 htri h (by dsimp [n]; omega) hv
    exact ⟨n, by dsimp [n]; omega, r, x, l, w, hx, hv, hf⟩

#print axioms bounded_support_iff

end
end RailBridge.Subdivision
