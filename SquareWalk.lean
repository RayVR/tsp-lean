import SquareLinks

/-!
# A tour from the two choices at each square

The internal edges include the repairs. A repair has two copies.
The Euler circuit gives one tour for all symmetric metrics.
-/

namespace RailBridge

open Finset RailMixture TSPRealTours

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

omit [DecidableEq I] in
theorem sidePort_sum (R : Equiv.Perm (I × Bool)) (t : I × Bool → Bool)
    (w : (I × Bool) × Bool → ℝ) :
    (∑ j, w j) = ∑ p, (w (sidePort R t p false) + w (sidePort R t p true)) := by
  rw [← Equiv.sum_comp (squareSlots R t) w, Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, squareSlots_apply]
  ring

omit [DecidableEq I] in
private theorem squareEdge_sum (R : Equiv.Perm (I × Bool)) (t : I × Bool → Bool)
    (y : I × Bool → Bool) (q : I × Bool → Bool) (w : (I × Bool) × Bool → ℝ) :
    (∑ j ∈ squareEdges R t y q, w j) =
      ∑ p, ((if y p then w (sidePort R t p false) else 0) +
        if q p then w (sidePort R t p true) else 0) := by
  classical
  have h := sidePort_sum R t (fun j => if j ∈ squareEdges R t y q then w j else 0)
  simpa [← sum_filter] using h

theorem square_walk [Nontrivial V]
    (r : V) (L : I × Bool → List V) (hcover : ∀ v, ∃ i, v ∈ L i)
    (hL : ∀ i, 2 ≤ (L i).length)
    (R : Equiv.Perm (I × Bool)) (t : I × Bool → Bool) (D : Finset I) (u : I × Bool → Bool)
    (q : I × Bool → Bool) (k : Bool)
    (htri : ∀ p, R (R (R p)) = p)
    (hD : ∀ p : I × Bool, (if p.1 ∈ D then 1 else 0) +
      (if (R p).1 ∈ D then 1 else 0) + (if (R (R p)).1 ∈ D then 1 else 0) = (1 : ℕ))
    (hu : ∀ p, u p ≠ u (twin p))
    (hleg : ∀ p : I × Bool, p.1 ∈ D → u p = true →
      innerBit R t D q (R p) ≠ innerBit R t D q (R (R p)))
    (hq : ∀ p : I × Bool, if p.1 ∈ D then q p = true else q p ≠ q (twin p))
    (hall : Connected (fun j : (I × Bool) × Bool => (j.1, (squareCaps R t j).1)) univ) :
    ∃ l, IsTour r l ∧
    ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j k, c i k ≤ c i j + c j k) →
      let w := fun j => c (portCity r L j) (portCity r L (squareCaps R t j))
      let a := fun p => w (sidePort R t p false)
      let b := fun p => w (sidePort R t p true)
      let y := innerBit R t D q
      let h := repairBit R D u y k
      pathCost c r l r ≤ (∑ p : I × Bool, (line c (L p) + if p.1 ∈ D then line c (L p) else 0)) +
        ∑ p, ((if y p then a p else 0) + (if q p then b p else 0) +
          2 * (if h p then a p else 0)) := by
  let C := squareCaps R t
  let tag := fun j => (j.1, (C j).1)
  let link := fun j => (portCity r L j, portCity r L (C j))
  let S := squareEdges R t (innerBit R t D q) q
  let F := squareEdges R t (repairBit R D u (innerBit R t D q) k) (fun _ => false)
  let B := univ.filter fun p : I × Bool => p.1 ∈ D
  have hloc (j) : (link j).1 ∈ L (tag j).1 ∧ (link j).2 ∈ L (tag j).2 :=
    ⟨portCity_mem r L hL j, portCity_mem r L hL (C j)⟩
  have hp (j) : (portDegree C S j : ZMod 2) = if j.1 ∈ B then 0 else 1 := by
    simpa [B] using squareEdges_parity R t D q hD hq j
  have hc := paired_squares_connected R t D u (innerBit R t D q) q k
    htri hD hu hleg hq hall
  obtain ⟨l, hl, he⟩ := fixed_walk r L hcover hL tag link hloc Bᶜ S F
    (fun f => factor_parity C S B hp (f ∘ portCity r L)) hc
  refine ⟨l, hl, ?_⟩
  intro c hsym h0 ht w a b y h
  have hi := he c hsym h0 ht
  rw [compl_compl] at hi
  change pathCost c r l r ≤ _ + (∑ j ∈ S, w j) + 2 * ∑ j ∈ F, w j at hi
  have hf : (∑ j ∈ F, w j) = ∑ p, if h p then a p else 0 := by
    simpa [a] using squareEdge_sum R t h (fun _ => false) w
  have hs : (∑ j ∈ S, w j) = ∑ p, ((if y p then a p else 0) + if q p then b p else 0) :=
    squareEdge_sum R t y q w
  rw [hs, hf] at hi
  simp only [B, sum_filter] at hi
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← add_assoc]
  exact hi

#print axioms square_walk

end RailBridge
