import PairLinks
import PairBits
import PairTransport

/-!
# Connections between the two ends of a chain

On an unmatched chain, one selected row joins each pair of parallel rails.
On a matched chain, the two cross edges occur at each square.
Thus equality of the two labels at one end implies equality at the other end.
-/

namespace RailBridge

open Finset RailMixture TSPRealTours

variable {V B : Type} [DecidableEq V] [DecidableEq B]
    (a : Equiv.Perm (V × Bool)) (R : Equiv.Perm (B × Bool))
    (j : V × Bool → B × Bool) (i : B × Bool → V × Bool)
    (t : V × Bool → Bool) (D : Finset B) (q : B × Bool → Bool)

omit [DecidableEq V] in
theorem pair_cross (hj : ∀ p, j (twin p) = twin (j p))
    (hq : ∀ p : B × Bool, if p.1 ∈ D then q p = true else q p ≠ q (twin p)) (p : V × Bool) :
    if pairMark j D p.1 then q (j p) = true else q (j p) ≠ q (j (twin p)) := by
  simpa [pairMark_eq j D hj, hj] using hq (j p)

theorem chain_links [Fintype V] [Nonempty B]
    (u : B × Bool → Bool) (k : Bool)
    (hj : ∀ p, j (twin p) = twin (j p))
    (hd : ∀ p, a (a p) = p → j (a p) = twin (j p))
    (hi : ∀ p, a (a (i p)) ≠ i p)
    (hji : ∀ p, j (i p) = p)
    (hij : ∀ p, a (a p) ≠ p → i (j p) = p)
    (ha : ∀ p, a (i p) = i (R p))
    (htri : ∀ p, R (R (R p)) = p)
    (hD : ∀ p : B × Bool, (if p.1 ∈ D then 1 else 0) +
      (if (R p).1 ∈ D then 1 else 0) + (if (R (R p)).1 ∈ D then 1 else 0) = (1 : ℕ))
    (hu : ∀ p, u p ≠ u (twin p))
    (hleg : ∀ p : B × Bool, p.1 ∈ D → u p = true →
      innerBit R (t ∘ i) D q (R p) ≠ innerBit R (t ∘ i) D q (R (R p)))
    (hq : ∀ p : B × Bool, if p.1 ∈ D then q p = true else q p ≠ q (twin p))
    (hall : Connected (fun w : (V × Bool) × Bool => (w.1, (squareCaps a t w).1)) univ) :
    let y := innerBit R (t ∘ i) D q
    let h := repairBit R D u y k
    Connected (fun w : (V × Bool) × Bool => (w.1, (squareCaps a t w).1))
      (squareEdges a t (pairRow a j t D (q ∘ j)) (q ∘ j) ∪
        squareEdges a t (pairRepair a j h) (fun _ => false)) := by
  intro y h
  obtain ⟨b⟩ := ‹Nonempty B›
  refine pair_links a t (pairMark j D) _ _ _ ⟨_, Or.inl (hi (b,false))⟩ hall
    (pair_cross j D q hj hq) ?_
  intro f hsel he
  have hsel' (p : B × Bool) (hp : y p = true ∨ h p = true) :
      f (i (R p)) = f (i (R (R p))) := by
    have h₀ := hsel (i p) (by
      rw [pairRow_end a R j i t D (q ∘ j) hi hji ha]
      have hh : (q ∘ j) ∘ i = q := by funext z; simp [hji]
      simpa [pairRepair, hi, hji, hh] using hp)
    simpa [ha] using h₀
  have he' (p : B × Bool) (hp : p.1 ∈ D) :
      f (i (R p)) = f (i (R (R p))) ↔
        f (i (R (twin p))) = f (i (R (R (twin p)))) := by
    let x := fun z => decide (f (a z) = f (a (a z)))
    have hx (z) (hz : a (a z) = z) : x (a z) = x z := by simp [x, hz, eq_comm]
    have htrans := pair_transport a j i hj hd hi hji hij x hx p
      (fun z hz => decide_eq_decide.mpr (he z (by simp [pairMark_eq j D hj, hz, hp])))
    simpa [x, ha] using htrans
  have ht := local_triangle_links R D u y k htri hD hu hleg (f ∘ i) hsel' he'
  intro p hp
  by_cases h₂ : a (a p) = p
  · have hm : (j p).1 ∉ D := by simpa [h₂, pairMark_eq j D hj] using hp
    rcases pairRow_inside a j t D (q ∘ j) hd p h₂ hm with h₀ | h₀
    · simpa [h₂, eq_comm] using hsel p (Or.inl h₀)
    · simpa [h₂] using hsel (a p) (Or.inl h₀)
  · obtain ⟨z, rfl⟩ := show ∃ z, i z = p from ⟨_, hij p h₂⟩
    exact (ht z).trans (congrArg f (ha z).symm)

#print axioms chain_links

end RailBridge
