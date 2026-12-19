import SquareEight
import TriangleMixture

/-!
# A mixture on chains between triangles

A distribution of perfect matchings gives each chain mass one third.
Each matching contributes eight tours with equal conditional weights.
-/

namespace RailBridge

open Finset RailMixture TSPRealTours

variable {V B X : Type} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
    [Fintype X] [DecidableEq X]

theorem mixed_square_tours [Nontrivial X]
    (r : X) (L : V × Bool → List X) (hcover : ∀ x, ∃ p, x ∈ L p)
    (hL : ∀ p, 2 ≤ (L p).length)
    (a : Equiv.Perm (V × Bool)) (R : Equiv.Perm (B × Bool))
    (j : V × Bool → B × Bool) (i : B × Bool → V × Bool)
    (t : V × Bool → Bool)
    (hj : ∀ p, j (twin p) = twin (j p))
    (hd : ∀ p, a (a p) = p → j (a p) = twin (j p))
    (hi : ∀ p, a (a (i p)) ≠ i p)
    (hji : ∀ p, j (i p) = p)
    (hij : ∀ p, a (a p) ≠ p → i (j p) = p)
    (ha : ∀ p, a (i p) = i (R p))
    (hR : ∀ p, p.1 ≠ (R p).1)
    (h4R : ∀ g : B → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : B × Bool => g p.1 ≠ g (R p).1).card)
    (htri : ∀ p, R (R (R p)) = p)
    (hall : Connected (fun w : (V × Bool) × Bool => (w.1, (squareCaps a t w).1)) univ) :
    ∃ (J : Type) (_ : Fintype J) (w : J → ℝ) (l : J → List X),
      (∀ u, 0 ≤ w u) ∧ (∑ u, w u) = 1 ∧ (∀ u, IsTour r (l u)) ∧
    ∀ c : X → X → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ u, w u * pathCost c r (l u) r) ≤
        4 / 3 * ((∑ p, line c (L p)) + portSum r L (squareCaps a t) c / 2) := by
  obtain ⟨K, hK, w, D, hw, hs, hD, hp⟩ := triangle_mixture R hR h4R htri
  choose l hl he using fun k =>
    square_eight r L hcover hL a R j i t (D k) hj hd hi hji hij ha hR htri (hD k) hall
  let J := K × Bool × Bool × Bool
  let v := fun u : J => w u.1 / 8
  let ls := fun u : J => l u.1 u.2.1 u.2.2.1 u.2.2.2
  refine ⟨J, inferInstance, v, ls, fun _ => div_nonneg (hw _) (by norm_num), ?_,
    fun _ => hl _ _ _ _, ?_⟩
  · rw [Fintype.sum_prod_type]
    apply Eq.trans _ hs
    apply sum_congr rfl
    intro k _
    simp [v]
    ring
  intro c hc h0 ht
  let W := fun u => c (portCity r L u) (portCity r L (squareCaps a t u))
  let A := fun p => W (sidePort a t p false)
  let b := fun p => W (sidePort a t p true)
  have hav := square_average a j w D hs hp (fun p => line c (L p)) A b
  have hwc : portSum r L (squareCaps a t) c = ∑ p, (A p + b p) := sidePort_sum a t W
  rw [hwc]
  suffices hh : 8 * (∑ u, v u * pathCost c r (ls u) r) ≤
      8 * (4 / 3 * ((∑ p, line c (L p)) + (∑ p, (A p + b p)) / 2)) by linarith only [hh]
  rw [← hav, Fintype.sum_prod_type, mul_sum]
  refine sum_le_sum fun k _ => ?_
  have h := mul_le_mul_of_nonneg_left (he k c hc h0 ht) (hw k)
  apply le_trans _ h
  simp only [v, ls, Fintype.sum_prod_type, ← mul_sum]
  exact le_of_eq (by ring)

#print axioms mixed_square_tours

end RailBridge
