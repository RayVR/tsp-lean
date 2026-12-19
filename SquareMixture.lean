import DigonTours
import MixedSquares
import PairCompress

/-!
# One tour mixture at four thirds for square points

Each vertex has two or three incident edges. Each mark has an independent port order.
The chain lengths are arbitrary. The graph can also be one cycle.
-/

namespace RailBridge

open Finset RailMixture TSPRealTours FractionalCuts

variable {V X : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]

theorem squareCaps_connected
    (a : Equiv.Perm (V × Bool)) (ha : ∀ p, p.1 ≠ (a p).1)
    (h4 : ∀ g : V → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : V × Bool => g p.1 ≠ g (a p).1).card)
    (hshape : ∀ p, a (a p) = p ∨ a (a (a p)) = p) (t : V × Bool → Bool) :
    Connected (fun j : (V × Bool) × Bool => (j.1, (squareCaps a t j).1)) univ := by
  intro g hg i j
  by_contra h
  have hb := squareCaps_four a ha h4 hshape t g ⟨i, j, h⟩
  rw [filter_eq_empty_iff.mpr (fun j _ hj => hj (hg j (mem_univ j))), card_empty] at hb
  omega

theorem square_tours [Nontrivial X]
    (r : X) (L : V × Bool → List X) (hcover : ∀ x, ∃ p, x ∈ L p)
    (hL : ∀ p, 2 ≤ (L p).length)
    (a : Equiv.Perm (V × Bool)) (t : V × Bool → Bool)
    (ha : ∀ p, p.1 ≠ (a p).1)
    (h4 : ∀ g : V → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : V × Bool => g p.1 ≠ g (a p).1).card)
    (hshape : ∀ p, a (a p) = p ∨ a (a (a p)) = p) :
    ∃ (J : Type) (_ : Fintype J) (w : J → ℝ) (l : J → List X),
      (∀ u, 0 ≤ w u) ∧ (∑ u, w u) = 1 ∧ (∀ u, IsTour r (l u)) ∧
    ∀ c : X → X → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ u, w u * pathCost c r (l u) r) ≤
        4 / 3 * ((∑ p, line c (L p)) + portSum r L (squareCaps a t) c / 2) := by
  have hall := squareCaps_connected a ha h4 hshape t
  by_cases ht : ∃ p, a (a p) ≠ p
  · obtain ⟨B, hB, R, j, i, hj, hd, hi, hji, hij, hr, hR, h4R, htri⟩ :=
      pair_compress a ha h4 hshape ht
    classical
    exact mixed_square_tours r L hcover hL a R j i t hj hd hi hji hij hr hR h4R htri hall
  push_neg at ht
  obtain ⟨l₀, l₁, l₂, h₀, h₁, h₂, he⟩ := digon_tours r L hcover hL a t ha ht hall
  refine ⟨Fin 3, inferInstance, fun _ => 1 / 3, ![l₀, l₁, l₂], by norm_num, by norm_num, ?_, ?_⟩
  · intro u
    fin_cases u <;> assumption
  intro c hc h0 htri
  simp [Fin.sum_univ_succ]
  linarith only [he c hc h0 htri]

/-- The point and the distribution of tours have no dependence on the cost. -/
theorem square_point_mixture
    (r : X) (L : V × Bool → List X) (hall : ∀ p, (L p).Nodup)
    (hd : ∀ p q, p ≠ q → (L p).Disjoint (L q))
    (hcover : ∀ x, ∃ p, x ∈ L p) (hL : ∀ p, 2 ≤ (L p).length)
    (hcard : 3 ≤ Fintype.card X)
    (a : Equiv.Perm (V × Bool)) (t : V × Bool → Bool)
    (ha : ∀ p, p.1 ≠ (a p).1)
    (h4 : ∀ g : V → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : V × Bool => g p.1 ≠ g (a p).1).card)
    (hshape : ∀ p, a (a p) = p ∨ a (a (a p)) = p) :
    ∃ x : X → X → ℝ, SubtourFeasible x ∧
      (∀ c : X → X → ℝ, (∀ i j, c i j = c j i) →
        objective c x = (∑ p, line c (L p)) + portSum r L (squareCaps a t) c / 2) ∧
      ∃ (J : Type) (_ : Fintype J) (w : J → ℝ) (l : J → List X),
        (∀ u, 0 ≤ w u) ∧ (∑ u, w u) = 1 ∧ (∀ u, IsTour r (l u)) ∧
    ∀ c : X → X → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j k, c i k ≤ c i j + c j k) →
        (∑ u, w u * pathCost c r (l u) r) ≤ 4 / 3 * objective c x := by
  letI : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  letI : Nonempty (V × Bool) := ⟨(hcover r).choose⟩
  obtain ⟨x, hx, he⟩ := exists_factor_point r L hall hd hcover hL (squareCaps a t)
    (squareCaps_ne a t ha) (squareCaps_four a ha h4 hshape t)
  obtain ⟨J, hJ, w, l, hw, hs, hl, h⟩ :=
    square_tours r L hcover hL a t ha h4 hshape
  refine ⟨x, hx, he, J, hJ, w, l, hw, hs, hl, ?_⟩
  intro c hc h0 ht
  rw [he c hc]
  exact h c hc h0 ht

#print axioms square_tours
#print axioms square_point_mixture

end RailBridge
