import TurnMix.Changes
import PortLoadTours

/-!
# Tours for paths with a bipartite graph after contraction

Each path can have any number of steps, including zero.
The upper bound saves two copies of every cap edge per unit of the multiplier.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture Subdivision Subdivision.LineCore Chords
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {R : Equiv.Perm (I × Bool)} {z : I → Bool}
open scoped Classical

open TSPRealTours RailMixture FractionalCuts

variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] {L : I → List V}

theorem tours_of_rows (hR : ∀ p, p.1 ≠ (R p).1)
    {m : ℕ} {f : Fin (3*(800*m)) → I × Bool → ℕ}
    (hf : SplitRows R 2 f) (ht : ∀ i, portTotal R f i = 2*(800*m))
    (hb : ∀ e, (∑ j, f j e) ≤ 1598*m) (r : V)
    (hcover : ∀ v, ∃ i, v ∈ L i) (hL : ∀ i, 1 ≤ (L i).length)
    {x : V → V → ℝ} (hv : ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
      objective c x = (∑ i, line c (L i)) + portSum r L R c / 2) :
    ∃ l : Fin (3*(800*m)) → List V, (∀ j, IsTour r (l j)) ∧
      ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
        (∀ u v, 0 ≤ c u v) → (∀ u v z, c u z ≤ c u v + c v z) →
        (∑ j, pathCost c r (l j) r) ≤ 3200*m * objective c x - 2*m * portSum r L R c := by
  have he (j p) : portBit R (f j) p = portBit R (f j) (p.1,false) := by
    obtain ⟨i,b⟩ := p
    cases b
    · rfl
    exact ((even_iff_bits hR (f j) i).mp (hf.1 j i)).symm
  obtain ⟨l,hl,hcost⟩ := port_load_tours r hcover hL (Fintype.card_fin _) he
    (fun i => (ht i).ge) hf.2.2.1 hb
  refine ⟨l,hl,fun c hs hz' hc htri => ?_⟩
  apply (hcost c hs hz' hc htri).trans
  rw [hv c hs]
  simp only [portSum,Nat.cast_mul,Nat.cast_ofNat,← mul_sum]
  exact le_of_eq (by ring)

/-- The list of tours and the gain on cap edges hold for all symmetric metrics.
The multiplier depends only on the rotation. -/
theorem rotation_tours (hn : 4 ≤ Fintype.card I) (hz : ∀ p, z p.1 ≠ z (R p).1)
    (hw : Ten.CutBound (edge R)) (r : V)
    (hcover : ∀ v, ∃ i, v ∈ L i) (hL : ∀ i, 1 ≤ (L i).length)
    {x : V → V → ℝ} (hv : ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
      objective c x = (∑ i, line c (L i)) + portSum r L R c / 2) :
    let m := (allCycles (edge R)).card * Fintype.card (Coloring (edge R))
    0 < m ∧ ∃ l : Fin (3*(800*m)) → List V, (∀ j, IsTour r (l j)) ∧
      ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
        (∀ u v, 0 ≤ c u v) → (∀ u v z, c u z ≤ c u v + c v z) →
        (∑ j, pathCost c r (l j) r) ≤ 3200*m * objective c x - 2*m * portSum r L R c := by
  have hR : ∀ p, p.1 ≠ (R p).1 := fun p h => hz p (congrArg z h)
  obtain ⟨hm,f,hf,ht,hb⟩ := exact_rotation hn hz hw
  exact ⟨hm,tours_of_rows hR hf ht hb r hcover hL hv⟩

#print axioms rotation_tours

end
end RailBridge.FactorSwap
