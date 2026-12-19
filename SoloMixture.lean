import SoloSquare
import MatchedTours

/-!
# Preservation of the weights of the matching distribution

Each rail receives one more copy when its label belongs to the matching.
A row or cross edge has at most one copy.
If the matching contains its label, the edge has no copy.
-/

namespace RailBridge.Subdivision

open Finset RailMixture TSPRealTours FractionalCuts

variable {V B X J : Type} [Fintype V] [DecidableEq V] [DecidableEq B]
    [Fintype X] [DecidableEq X] [Fintype J]

omit [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X] in
private theorem share_sum (w : J → ℝ) (hw : ∑ k, w k = 1)
    (D : J → Finset B) (hd : ∀ x, (∑ k, w k * if x ∈ D k then 1 else 0) = 1 / 3)
    (x y z : B) (r A b : ℝ) :
    (∑ k, w k * (r + (if x ∈ D k then r else 0) +
      ((if y ∈ D k then 0 else A) + if z ∈ D k then 0 else b))) = 4 / 3 * (r + (A + b) / 2) := by
  have he (k : J) :
      w k * (r + (if x ∈ D k then r else 0) +
        ((if y ∈ D k then 0 else A) + if z ∈ D k then 0 else b)) =
        w k * (r + A + b) + w k * (if x ∈ D k then 1 else 0) * r -
        w k * (if y ∈ D k then 1 else 0) * A - w k * (if z ∈ D k then 1 else 0) * b := by
    split_ifs <;> ring
  simp_rw [he]
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, hw, hd]
  ring

theorem matching_square_tours [Nontrivial X]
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
    (hsep : ∀ p, a (a p) = p ∨ a (a (twin p)) = twin p)
    (htri : ∀ p, R (R (R p)) = p)
    (hall : Connected (fun w : (V × Bool) × Bool => (w.1, (squareCaps a t w).1)) univ)
    (x : X → X → ℝ)
    (hx : ∀ c : X → X → ℝ, (∀ x y, c x y = c y x) →
      objective c x = (∑ p, line c (L p)) + portSum r L (squareCaps a t) c / 2)
    (w : J → ℝ) (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1)
    (D : J → Finset B) (hm : ∀ k, Matching R (D k))
    (hb : ∀ x, (∑ k, w k * if x ∈ D k then 1 else 0) = 1 / 3) :
    ∃ l : J → List X, Fixed r x l w := by
  choose l hl he using fun k =>
    priority_tour a R j i t (D k) r L hcover hL hj hd hi hji hij ha hsep htri (hm k) hall
  refine ⟨l, hl, hw, hw1, ?_⟩
  intro c hc h0 ht
  let W := fun u => c (portCity r L u) (portCity r L (squareCaps a t u))
  let A := fun p => W (sidePort a t p false)
  let b := fun p => W (sidePort a t p true)
  have hwc : portSum r L (squareCaps a t) c = ∑ p, (A p + b p) := sidePort_sum a t W
  rw [hx c hc, hwc]
  apply le_trans (sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (he k c hc h0 ht) (hw k)))
  simp only [mul_sum]
  rw [sum_comm, sum_div, ← sum_add_distrib, mul_sum]
  exact le_of_eq (sum_congr rfl (fun p _ => share_sum w hw1 D hb _ _ _ _ _ _))

theorem Cover.square_tours [Nontrivial X]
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
    (hsep : ∀ p, a (a p) = p ∨ a (a (twin p)) = twin p)
    (htri : ∀ p, R (R (R p)) = p)
    (hall : Connected (fun w : (V × Bool) × Bool => (w.1, (squareCaps a t w).1)) univ)
    {x : X → X → ℝ}
    (hx : ∀ c : X → X → ℝ, (∀ x y, c x y = c y x) →
      objective c x = (∑ p, line c (L p)) + portSum r L (squareCaps a t) c / 2)
    {k : ℕ} (hk : 0 < k) (h : Cover R k) : EqualTours r x k := by
  obtain ⟨D, hm, hb⟩ := h
  apply matching_square_tours r L hcover hL a R j i t hj hd hi hji hij ha hsep htri hall
    x hx _ (fun _ => by positivity) _ D hm
  · intro b
    simp only [← mul_sum, sum_boole, hb]
    field_simp
    ring
  · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    field_simp

#print axioms matching_square_tours
#print axioms Cover.square_tours

end RailBridge.Subdivision
