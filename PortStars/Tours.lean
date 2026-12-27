import PortStars.Cuts

/-!
# Twelve tours with all links free of repair

Split the links into two closed spanning trails in the quotient.
Minimum cut six suffices, as do three disjoint connected spanning sets.
The block sizes, their numbers of links and the number of blocks are unrestricted.
-/

namespace RailBridge.SixBlock
open Finset Paired Uniform PairRank TSPRealTours FractionalCuts
noncomputable section

variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] {g : E → V × V} {l : V → I}

omit [Fintype I] in
theorem port_onto (h : ∀ i, PortCondition g (block l i)) : Function.Surjective l := by
  intro i
  suffices (block l i).Nonempty by
    obtain ⟨v,hv⟩ := this
    exact ⟨v,mem_block.mp hv⟩
  rcases h i with h|⟨_,h|⟨_,h⟩⟩|⟨S,T,h⟩
  · exact card_pos.mp (by omega)
  · obtain ⟨e,he⟩ := card_pos.mp (show 0 < (border g (block l i)).card by omega)
    exact ⟨_,pin_mem he⟩
  · exact card_pos.mp (by omega)
  exact h.core.mono h.subset

/-- A cut test suffices in place of the two trails. -/
theorem port_circuits (hd : ∀ v, (star g v).card = 4)
    (h : ∀ i, PortCondition g (block l i))
    (hcut : ∀ A : Finset I, A.Nonempty → A ≠ univ →
      6 ≤ (border (Prod.map l l ∘ g) A).card) :
    TwoSpanningCircuits (Prod.map l l ∘ g) :=
  quotient_circuits (port_quartic hd h (fun A ha hh => le_trans (by decide) (hcut A ha hh)))
    (port_onto h) hcut

/-- Any one edge per block can join all the links in the saving.
One list of twelve tours serves all symmetric metrics. -/
theorem port_tours [Nontrivial V] (hd : ∀ v, (star g v).card = 4)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (h : ∀ i, PortCondition g (block l i))
    (hq : TwoSpanningCircuits (Prod.map l l ∘ g))
    (Z : Finset E) (hz : ∀ i, (inside g (block l i) ∩ Z).card ≤ 1) (r : V) :
    SubtourFeasible (graphPoint 4 g) ∧
    ∃ L : Fin 2 × Fin 3 × Bool → List V, (∀ i, IsTour r (L i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k : V, c i k ≤ c i j + c j k) →
      (∑ i, pathCost c r (L i) r) / 12 ≤
        4 / 3 * objective c (graphPoint 4 g) - (∑ e ∈ Z ∪ changes g l, c (g e).1 (g e).2) / 6 := by
  have hg := port_quartic hd h hq.cuts
  exact ⟨hg.feasible hl,
    quotient_tours hg (port_onto h) (fun i => (h i).responds hg hl) hq Z hz r⟩

/-- A uniform saving for bounded block sizes. -/
theorem uniform_port_tours [Nontrivial V] (hd : ∀ v, (star g v).card = 4)
    (hl : ∀ e, (g e).1 ≠ (g e).2) (h : ∀ i, PortCondition g (block l i))
    (hq : TwoSpanningCircuits (Prod.map l l ∘ g))
    (m : ℕ) (hm : 0 < m) (hm' : ∀ i, (inside g (block l i)).card ≤ m) (r : V) :
    ∃ L : Fin (m * 2) × Fin 3 × Bool → List V, (∀ i, IsTour r (L i)) ∧
      ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      (∑ i, pathCost c r (L i) r) / (12 * m) ≤
        (4 / 3 - 1 / (3 * m)) * objective c (graphPoint 4 g) -
          (m - 1 : ℝ) / (6 * m) * ∑ e ∈ changes g l, c (g e).1 (g e).2 := by
  have hg := port_quartic hd h hq.cuts
  exact uniform_tours hg (port_onto h) (fun i => (h i).responds hg hl) hq m hm hm' r

#print axioms port_circuits
#print axioms port_tours
#print axioms uniform_port_tours

end
end RailBridge.SixBlock
