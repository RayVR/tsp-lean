import SquareChainPrice
import FixedMetrics

/-!
# Projection of a square system to the steps of a cubic graph

All cities of each unit path have the same image.
Each cross edge then has the cost of one step of the subdivided graph.
The two half weights give a total of one.
-/

namespace RailBridge.Subdivision

open Finset RailMixture TSPRealTours FractionalCuts

variable {V B X : Type} [Fintype V] [Fintype B] [Fintype X]

omit [Fintype V] [Fintype X] in
private theorem line_of_constant (c : V → V → ℝ) (hz : ∀ x, c x x = 0) (P : X → V) (v : V)
    (l : List X) (h : ∀ x ∈ l, P x = v) : line (fun x y => c (P x) (P y)) l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y l =>
      rw [line, h x (by simp), h y (by simp), hz, zero_add]
      exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz))

theorem chain_projection [DecidableEq B] {n : ℕ}
    (r : X) (L : (B × Fin n) × Bool → List X)
    (hd : ∀ p q, p ≠ q → (L p).Disjoint (L q))
    (hcover : ∀ x, ∃ p, x ∈ L p) (hL : ∀ p, 2 ≤ (L p).length)
    (R : Equiv.Perm (B × Bool))
    (a : Equiv.Perm ((B × Fin n) × Bool)) (t : (B × Fin n) × Bool → Bool)
    (π : (B × Fin n) × Bool → City B n) (hs : Function.Surjective π)
    (hπ : ∀ p, π p = (p.1.1, if p.2 then p.1.2.succ else p.1.2.castSucc))
    (i : B × Bool → (B × Fin n) × Bool)
    (hi : ∀ p, π (i p) = tip n p)
    (ha : ∀ p, a (i p) = i (R p))
    (hpair : ∀ p, a (a p) = p → π (a p) = π p)
    (hij : ∀ p, a (a p) ≠ p → ∃ z, i z = p)
    (x : X → X → ℝ)
    (hx : ∀ c : X → X → ℝ, (∀ u v, c u v = c v u) →
      objective c x = (∑ p, line c (L p)) + portSum r L (squareCaps a t) c / 2) :
    RailProjection n R x := by
  classical
  choose j hj using hcover
  let P := π ∘ j
  have he (p u) (hu : u ∈ L p) : P u = π p := by
    apply congrArg π
    by_contra h
    exact List.disjoint_left.mp (hd _ _ h) (hj u) hu
  have he' (z) : P (portCity r L z) = π z.1 := he _ _ (portCity_mem r L hL z)
  refine ⟨P, ?_, ?_⟩
  · intro y
    obtain ⟨p, rfl⟩ := hs y
    exact ⟨_, he' (p,false)⟩
  intro w c hc hz ht h₀ hstep
  rw [hx _ (fun _ _ => hc _ _), sum_eq_zero (fun p _ => line_of_constant c hz P _ _ (he p)),
    zero_add]
  simpa only [portSum, he'] using square_chain_price n R a t π hπ i hi ha hpair hij
    c hc hz ht h₀ w hstep

#print axioms chain_projection

end RailBridge.Subdivision
