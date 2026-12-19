import ChainProjection
import SoloMixture
import SquareChain
import SquareChainCut
import SquareMixture
import TourSupportLimit
import SixTours

/-!
# Tour support on chains of squares

Two squares on each edge suffice for the construction from perfect matchings.
The reverse implication uses test costs on a projection of the cities to a subdivided graph.
-/

namespace RailBridge.Subdivision

open Finset RailMixture TSPRealTours FractionalCuts

variable {B X : Type} [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X] {n : ℕ}

theorem chain_realization
    (hn : 2 ≤ n) (R : Equiv.Perm (B × Bool)) (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ g : B → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : B × Bool => g p.1 ≠ g (R p).1).card)
    (htri : ∀ p, R (R (R p)) = p) (t : (B × Fin n) × Bool → Bool)
    (r : X) (L : (B × Fin n) × Bool → List X)
    (hd : ∀ p q, p ≠ q → (L p).Disjoint (L q))
    (hcover : ∀ x, ∃ p, x ∈ L p) (hL : ∀ p, 2 ≤ (L p).length)
    (hcard : 3 ≤ Fintype.card X)
    {x : X → X → ℝ}
    (hx : ∀ c : X → X → ℝ, (∀ u v, c u v = c v u) →
      objective c x = (∑ p, line c (L p)) + portSum r L (squareCaps (chainPerm hn R) t) c / 2) :
    RailProjection n R x ∧
    (∀ (J : Type) [Fintype J], Balanced R J → ∃ (l : J → List X) (w : J → ℝ), Fixed r x l w) ∧
    (∀ k, 0 < k → Cover R k → EqualTours r x k) := by
  letI : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨hne, hshape, hsep, hdg, hi, hij, hpair⟩ := chainPerm_properties hn R hR htri
  have ha := chainPerm_end hn R
  have h4a := square_chain_cut n hn R hR htri h4 (chainEnd hn) (fun _ => rfl) _
    ha (chainPerm_step hn R)
  have hc := squareCaps_connected _ hne h4a hshape t
  refine ⟨chain_projection r L hd hcover hL R _ t _ (chainCity_surjective hn) (fun _ => rfl)
    _ (chainCity_end hn) ha hpair (fun p hp => ⟨_, hij p hp⟩) x hx, ?_, ?_⟩
  · rintro J _ ⟨D, w, hm, hw, hs, hb⟩
    obtain ⟨l, hl⟩ := matching_square_tours r L hcover hL _ R chainLabel (chainEnd hn) t
      (fun _ => rfl) hdg hi (chainLabel_end hn) hij ha hsep htri hc x hx w hw hs D hm hb
    exact ⟨l, w, hl⟩
  intro k hk h
  exact Cover.square_tours r L hcover hL _ R chainLabel (chainEnd hn) t (fun _ => rfl)
    hdg hi (chainLabel_end hn) hij ha hsep htri hc hx hk h

/-- Each edge has a chain of n squares. The lengths of all unit paths are independent. -/
theorem square_chain_point
    (hn : 2 ≤ n) (R : Equiv.Perm (B × Bool)) (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ g : B → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : B × Bool => g p.1 ≠ g (R p).1).card)
    (htri : ∀ p, R (R (R p)) = p) (t : (B × Fin n) × Bool → Bool)
    (r : X) (L : (B × Fin n) × Bool → List X)
    (hd : ∀ p q, p ≠ q → (L p).Disjoint (L q))
    (hcover : ∀ x, ∃ p, x ∈ L p) (hL : ∀ p, 2 ≤ (L p).length)
    (hcard : 3 ≤ Fintype.card X) (hnodup : ∀ p, (L p).Nodup) :
    ∃ x, SubtourFeasible x ∧
      (∀ c : X → X → ℝ, (∀ u v, c u v = c v u) →
      objective c x = (∑ p, line c (L p)) + portSum r L (squareCaps (chainPerm hn R) t) c / 2) ∧
      RailProjection n R x ∧
      (∀ (J : Type) [Fintype J], Balanced R J → ∃ (l : J → List X) (w : J → ℝ), Fixed r x l w) ∧
      (∀ k, 0 < k → Cover R k → EqualTours r x k) := by
  letI : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  letI : Nonempty ((B × Fin n) × Bool) := ⟨(hcover r).choose⟩
  obtain ⟨hne, hshape, _⟩ := chainPerm_properties hn R hR htri
  have h4a := square_chain_cut n hn R hR htri h4 (chainEnd hn) (fun _ => rfl) _
    (chainPerm_end hn R) (chainPerm_step hn R)
  obtain ⟨x, hx, he⟩ := exists_factor_point r L hnodup hd hcover hL _
    (squareCaps_ne _ t hne) (squareCaps_four _ hne h4a hshape t)
  exact ⟨x, hx, he, chain_realization hn R hR h4 htri t r L hd hcover hL hcard he⟩

/-- The graph has no effect on the choice of the constant for each support size.
Weights can change when the tours give the matchings. -/
theorem chain_support_iff (J : Type) [Fintype J] :
    ∃ C : ℕ, ∀ {B X : Type} [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X] {n : ℕ}
      (hn : 2 ≤ n) (R : Equiv.Perm (B × Bool)) (t : (B × Fin n) × Bool → Bool)
      (r : X) (L : (B × Fin n) × Bool → List X) {x : X → X → ℝ},
    (∀ p, p.1 ≠ (R p).1) →
    (∀ g : B → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : B × Bool => g p.1 ≠ g (R p).1).card) →
    (∀ p, R (R (R p)) = p) →
    (∀ p q, p ≠ q → (L p).Disjoint (L q)) →
    (∀ x, ∃ p, x ∈ L p) → (∀ p, 2 ≤ (L p).length) →
    3 ≤ Fintype.card X → Simple R → C * (Fintype.card B + 1) ≤ n →
    (∀ c : X → X → ℝ, (∀ u v, c u v = c v u) →
      objective c x = (∑ p, line c (L p)) + portSum r L (squareCaps (chainPerm hn R) t) c / 2) →
    ((∃ (l : J → List X) (w : J → ℝ), Fixed r x l w) ↔ Balanced R J) := by
  obtain ⟨C, hC⟩ := support_threshold J
  refine ⟨C, ?_⟩
  intro B X _ _ _ _ n hn R t r L x hR h4 htri hd hcover hL hcard hs hN hx
  obtain ⟨hp, hb, _⟩ := chain_realization hn R hR h4 htri t r L hd hcover hL hcard hx
  exact ⟨fun ⟨_, _, hf⟩ => hC R hR h4 htri hs hp hN hf, hb J⟩

theorem chain_cover_iff [Nonempty B]
    (hn : 2 ≤ n) (R : Equiv.Perm (B × Bool)) (hR : ∀ p, p.1 ≠ (R p).1)
    (h4 : ∀ g : B → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : B × Bool => g p.1 ≠ g (R p).1).card)
    (htri : ∀ p, R (R (R p)) = p) (t : (B × Fin n) × Bool → Bool)
    (r : X) (L : (B × Fin n) × Bool → List X)
    (hd : ∀ p q, p ≠ q → (L p).Disjoint (L q))
    (hcover : ∀ x, ∃ p, x ∈ L p) (hL : ∀ p, 2 ≤ (L p).length)
    (hcard : 3 ≤ Fintype.card X)
    {x : X → X → ℝ} (hs : Simple R)
    (hx : ∀ c : X → X → ℝ, (∀ u v, c u v = c v u) →
      objective c x = (∑ p, line c (L p)) + portSum r L (squareCaps (chainPerm hn R) t) c / 2) :
    (∀ k, 0 < k → (8 * Fintype.card B + 2) * k + 3 ≤ n → (EqualTours r x k ↔ Cover R k)) ∧
    (64 * Fintype.card B + 18 ≤ n →
      (Supported r x 5 ↔ Cover R 1) ∧ (Supported r x 6 ↔ Cover R 2)) := by
  obtain ⟨hp, _, he⟩ := chain_realization hn R hR h4 htri t r L hd hcover hL hcard hx
  refine ⟨fun k hk hN => ⟨fun h => EqualTours.cover hR h4 htri hs h hp hk hN, he k hk⟩,
    fun hN => ⟨⟨Supported.five_cover hR h4 htri hs hN hp, ?_⟩,
      ⟨Supported.six_cover hR h4 htri hs hN hp, ?_⟩⟩⟩
  · intro h
    obtain ⟨l, hl⟩ := he 1 (by decide) h
    exact ⟨3, by decide, l, _, hl⟩
  intro h
  obtain ⟨l, hl⟩ := he 2 (by decide) h
  exact ⟨6, le_rfl, l, _, hl⟩

#print axioms chain_support_iff
#print axioms chain_cover_iff
#print axioms square_chain_point

end RailBridge.Subdivision
