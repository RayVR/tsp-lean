import LinkPairs.Rotation
import PortLoadTours

/-!
# Twelve tours for all path lengths

A cap edge with no repair saves two uses on the list.
The multiplier and the quotas do not depend on the rotation.
-/

namespace RailBridge.SixBlock
open Finset Uniform Paired PairRank FactorSwap Subdivision Subdivision.LineCore Chords
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {R : Equiv.Perm (I × Bool)}
    {Z : Finset (I × Bool)}
open scoped Classical

open TSPRealTours RailMixture FractionalCuts

variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] {L : I → List V}

theorem TwelveTurns.tours (h : TwelveTurns (edge R) Z) (hR : ∀ p, p.1 ≠ (R p).1)
    (r : V) (hcover : ∀ v, ∃ i, v ∈ L i) (hL : ∀ i, 1 ≤ (L i).length)
    {x : V → V → ℝ} (hv : ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
      objective c x = (∑ i, line c (L i)) + portSum r L R c / 2) :
    ∃ l : Fin 12 → List V, (∀ j, IsTour r (l j)) ∧
      ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
        (∀ u v, 0 ≤ c u v) → (∀ u v z, c u z ≤ c u v + c v z) →
        (∑ j, pathCost c r (l j) r) ≤ 16 * objective c x -
          2 * ∑ p ∈ Z, c (portCity r L p) (portCity r L (R p)) := by
  obtain ⟨f,hf,ht,hb⟩ := h.rotation hR
  have he (j p) : portBit R (f j) p = portBit R (f j) (p.1,false) := by
    obtain ⟨i,b⟩ := p
    cases b
    · rfl
    exact ((even_iff_bits hR (f j) i).mp (hf.1 j i)).symm
  obtain ⟨l,hl,hcost⟩ := port_load_tours (k := 4) (B := fun e => if e ∈ Z then 6 else 8)
    r hcover hL (Fintype.card_fin _) he (fun i => (ht i).ge) hf.2.2.1 hb
  refine ⟨l,hl,fun c hs hz hc htri => ?_⟩
  apply (hcost c hs hz hc htri).trans
  rw [hv c hs,saved_sum Z (fun p => c (portCity r L p) (portCity r L (R p)))]
  unfold portSum
  exact le_of_eq (by push_cast; ring)

#print axioms TwelveTurns.tours

end
end RailBridge.SixBlock
