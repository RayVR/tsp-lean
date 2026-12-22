import BlockFlexible
import BlockProjection
import FrameNetwork
import LiveMarked
import LiveRoot

/-!
# Connected colors and tours on cubic networks

Each core vertex has a copy of the same subdivided complete bipartite graph.
The local rows and the matching cover give all root prices on the resulting graph.
The Petersen example needs six or more positive samples for some marks.
-/

namespace Petersen.Blocks
open Finset RailBridge RailBridge.Paired RailBridge.Branch
noncomputable section

variable {B E : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    [Fintype E] [DecidableEq E] {d : B × Fin 3 ≃ E × Bool}

private local instance network_nontrivial : Nontrivial (E ⊕ (B × Fin 8)) := by
  let b := Classical.choice (inferInstance : Nonempty B)
  exact ⟨.inr (b,0), .inr (b,1), by simp⟩

theorem expanded_two_live (hd : Distinct d) (hc : ThreeCuts d) :
    TwoLive (network d piece) :=
  network_two_live hd hc piece_ports (fun i => by rw [piece_degree]; decide) piece_flexible

/-- The same hypothesis gives the marked rank test and the prices at each root. -/
theorem expanded_laws (hd : Distinct d) (hc : ThreeCuts d) :
    Marked (network d piece) ∧ ∀ u, RootedPrices (network d piece) u := by
  obtain ⟨hg,_,h6⟩ := network_atom hd hc
  have h := expanded_two_live hd hc
  exact ⟨h.marked,h.rooted hg h6⟩

open FractionalCuts TSPRealTours in
/-- For each network, one distribution gives the bound for all metrics. -/
theorem expanded_tours (hd : Distinct d) (hc : ThreeCuts d) (r : E ⊕ (B × Fin 8)) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (l : A → List (E ⊕ (B × Fin 8))),
      (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧ (∀ i, IsTour r (l i)) ∧
      ∀ c : (E ⊕ (B × Fin 8)) → (E ⊕ (B × Fin 8)) → ℝ,
      (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, q i * pathCost c r (l i) r) ≤
        (4 / 3 - 2 / (3 * (Fintype.card (E ⊕ (B × Fin 8)) : ℝ))) *
          objective c (graphPoint 4 (network d piece)) := by
  obtain ⟨hg,hl,h6⟩ := network_atom hd hc
  exact (expanded_two_live hd hc).tours hg hl h6 r

/-- The same graph has connected colors and needs six or more samples for some marks. -/
theorem connected_obstruction :
    TwoLive graph ∧ Marked graph ∧
    ∃ A D : Site → Wire, (∀ v, A v ∈ star graph v ∧ D v ∈ star graph v ∧ A v ≠ D v) ∧
      ∀ {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (X : Ω → Wire → Bool),
      (∀ i, 0 ≤ p i) → (∑ i, p i = 1) → (∀ i, Parity graph (X i)) →
      (∀ v, 2/3 ≤ sep p X (A v) (D v)) → 6 ≤ (univ.filter fun i => 0 < p i).card := by
  have h : TwoLive graph := expanded_two_live incidence_distinct incidence_three
  exact ⟨h,h.marked,obstruction.2.2.2.2.2.2.2⟩

#print axioms expanded_two_live
#print axioms expanded_laws
#print axioms expanded_tours
#print axioms connected_obstruction

end
end Petersen.Blocks
