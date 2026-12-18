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

include hR h4 htri hs in
theorem bounded_support_iff [Nonempty I] (J : Type) [Fintype J] :
    (∀ N : ℕ, ∃ n ≥ N, ∃ (r : City I n) (x : City I n → City I n → ℝ)
      (l : J → List (City I n)) (w : J → ℝ), SubtourFeasible x ∧ Value r R x ∧ Fixed r x l w) ↔
      Balanced R J := by
  constructor
  · intro h
    apply matching_limit
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((8 * (Fintype.card I : ℝ) + 2) / (3 * ε) + 2)
    obtain ⟨n, hn, r, x, l, w, _, hv, hf⟩ := h (max N (8 * Fintype.card I + 4))
    obtain ⟨h1, h2⟩ := max_le_iff.mp hn
    obtain ⟨D, hd, hu⟩ := Fixed.matchings hR h4 htri hs hf hv h2
    refine ⟨D, w, hd, hf.2.1, hf.2.2.1, ?_⟩
    intro i
    have hl : (2 : ℝ) < n := by exact_mod_cast (show 2 < n by omega)
    have hN' : (8 * (Fintype.card I : ℝ) + 2) / (3 * ε) < n - 2 := by
      linarith only [hN, show (N : ℝ) ≤ n by exact_mod_cast h1]
    rw [div_lt_iff₀ (by positivity)] at hN'
    apply le_of_mul_le_mul_left _ (show 0 < 3 * ((n : ℝ) - 2) by linarith)
    linarith only [hu i, hN']
  · intro h N
    let n := N + 2
    let r : City I n := (Classical.arbitrary I, 0)
    obtain ⟨x, hx, hv⟩ := uniform_rail_point (by dsimp [n]; omega) r R hR h4
    obtain ⟨l, w, hf⟩ := Balanced.tours hR h4 htri h (by dsimp [n]; omega) hv
    exact ⟨n, by dsimp [n]; omega, r, x, l, w, hx, hv, hf⟩

#print axioms bounded_support_iff

end
end RailBridge.Subdivision
