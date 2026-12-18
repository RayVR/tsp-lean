import SquareEight
import SquareAverage
import SquareCapCuts
import TriangleMixture

/-!
# One tour mixture at four thirds for a family of square points

At each vertex of a cubic graph, put three labels on a triangle.
For each edge, use one edge of each of the two triangles at its ends.
These two edges become opposite sides of a square. The two orders are possible.
-/

namespace RailBridge

open Finset RailMixture TSPRealTours FractionalCuts

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

theorem square_tours [Nontrivial V]
    (r : V) (L : I × Bool → List V) (hcover : ∀ v, ∃ i, v ∈ L i)
    (hL : ∀ i, 2 ≤ (L i).length)
    (R : Equiv.Perm (I × Bool)) (t : I × Bool → Bool)
    (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : I × Bool => g p.1 ≠ g (R p).1).card)
    (htri : ∀ p, R (R (R p)) = p) :
    ∃ (J : Type) (_ : Fintype J) (w : J → ℝ) (l : J → List V),
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧ (∀ j, IsTour r (l j)) ∧
    ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ j, w j * pathCost c r (l j) r) ≤
        4 / 3 * ((∑ p, line c (L p)) + portSum r L (squareCaps R t) c / 2) := by
  have hall : Connected (fun j : (I × Bool) × Bool => (j.1, (squareCaps R t j).1)) univ := by
    intro g hg i j
    by_contra h
    have hb := squareCaps_four R hR h4 htri t g ⟨i, j, h⟩
    rw [filter_eq_empty_iff.mpr (fun j _ hj => hj (hg j (mem_univ j))), card_empty] at hb
    omega
  obtain ⟨K, hK, w, D, hw, hs, hD, hp⟩ := triangle_mixture R hR h4 htri
  choose l hl he using fun k => square_eight r L hcover hL R t (D k) hR htri (hD k) hall
  let J := K × Bool × Bool × Bool
  let v := fun j : J => w j.1 / 8
  let ls := fun j : J => l j.1 j.2.1 j.2.2.1 j.2.2.2
  refine ⟨J, inferInstance, v, ls, fun j => div_nonneg (hw _) (by norm_num), ?_,
    fun _ => hl _ _ _ _, ?_⟩
  · rw [Fintype.sum_prod_type]
    apply Eq.trans _ hs
    apply sum_congr rfl
    intro k _
    simp [v]
    ring
  intro c hc h0 ht
  let W := fun j => c (portCity r L j) (portCity r L (squareCaps R t j))
  let a := fun p => W (sidePort R t p false)
  let b := fun p => W (sidePort R t p true)
  have ha := square_average w D hs hp (fun p => line c (L p)) a b
  have hwc : portSum r L (squareCaps R t) c = ∑ p, (a p + b p) := sidePort_sum R t W
  rw [hwc]
  suffices hh : 8 * (∑ j, v j * pathCost c r (ls j) r) ≤
      8 * (4 / 3 * ((∑ p, line c (L p)) + (∑ p, (a p + b p)) / 2)) by linarith only [hh]
  rw [← ha, Fintype.sum_prod_type, mul_sum]
  refine sum_le_sum fun k _ => ?_
  have h := mul_le_mul_of_nonneg_left (he k c hc h0 ht) (hw k)
  apply le_trans _ h
  simp only [v, ls, Fintype.sum_prod_type, ← mul_sum]
  exact le_of_eq (by ring)

/-- The point and the distribution of tours have no dependence on the cost. -/
theorem square_point_mixture
    (r : V) (L : I × Bool → List V) (hall : ∀ i, (L i).Nodup)
    (hd : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hcover : ∀ v, ∃ i, v ∈ L i) (hL : ∀ i, 2 ≤ (L i).length)
    (hcard : 3 ≤ Fintype.card V)
    (R : Equiv.Perm (I × Bool)) (t : I × Bool → Bool)
    (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ g : I → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : I × Bool => g p.1 ≠ g (R p).1).card)
    (htri : ∀ p, R (R (R p)) = p) :
    ∃ x : V → V → ℝ, SubtourFeasible x ∧
      (∀ c : V → V → ℝ, (∀ a b, c a b = c b a) →
        objective c x = (∑ p, line c (L p)) + portSum r L (squareCaps R t) c / 2) ∧
      ∃ (J : Type) (_ : Fintype J) (w : J → ℝ) (l : J → List V),
        (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧ (∀ j, IsTour r (l j)) ∧
    ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j k, c i k ≤ c i j + c j k) →
        (∑ j, w j * pathCost c r (l j) r) ≤ 4 / 3 * objective c x := by
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  letI : Nonempty (I × Bool) := ⟨(hcover r).choose⟩
  obtain ⟨x, hx, he⟩ := exists_factor_point r L hall hd hcover hL (squareCaps R t)
    (squareCaps_ne R t hR) (squareCaps_four R hR h4 htri t)
  obtain ⟨J, hJ, w, l, hw, hs, hl, h⟩ :=
    square_tours r L hcover hL R t hR h4 htri
  refine ⟨x, hx, he, J, hJ, w, l, hw, hs, hl, ?_⟩
  intro c hc h0 ht
  rw [he c hc]
  exact h c hc h0 ht

#print axioms square_tours
#print axioms square_point_mixture

end RailBridge
