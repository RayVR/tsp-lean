import TwistTours
import TreeDegree
import TreeDescent
import TreeCoverage

/-!
# Three fixed tours from bounds on the degree

The simple graph condition permits maximum degree seventeen.
The order condition permits parallel edges and vertices of unbounded degree.
-/

namespace RailBridge

open Finset RailMixture TSPRealTours FractionalCuts

noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V]
    (d : V × Bool → I) (a : Equiv.Perm (V × Bool))
    (ha : ∀ i j, a.SameCycle i j ↔ d i = d j)
    (hl : ∀ v, d (v,false) ≠ d (v,true))
    (t : V × Bool → Bool)
    {X : Type}
    [Fintype X] [DecidableEq X] [Nontrivial X]
    (r : X) (L : V × Bool → List X)
    (hnodup : ∀ i, (L i).Nodup) (hdisj : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (hcover : ∀ x, ∃ i, x ∈ L i) (hL : ∀ i, 2 ≤ (L i).length)
    [Fintype I] [DecidableEq I]

include ha hl hnodup hdisj hcover hL in
theorem covered_square_tours
    (hall : Connected (fun v => (d (v,false), d (v,true))) univ)
    (hr : ∀ P, 3 * repairRank (fun v => (d (v,false), d (v,true))) ∅ P ≤ 2 * P.card)
    (hb : ∃ color : I → Fin 3, ∀ A : Finset V,
      ((univ.filter fun v => color (d (v,false)) = color (d (v,true))) \ A).card +
        3 * repairRank (fun v => (d (v,false), d (v,true))) ∅ A ≤
        3 * repairRank (fun v => (d (v,false), d (v,true))) ∅ univ) :
    ∃ x : X → X → ℝ, SubtourFeasible x ∧
      (∀ c : X → X → ℝ, (∀ i j, c i j = c j i) →
        objective c x = (∑ p, line c (L p)) + portSum r L (squareCaps a t) c / 2) ∧
      ∃ l₀ l₁ l₂, IsTour r l₀ ∧ IsTour r l₁ ∧ IsTour r l₂ ∧
        ∀ c : X → X → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
          (∀ i j k, c i k ≤ c i j + c j k) →
          pathCost c r l₀ r + pathCost c r l₁ r + pathCost c r l₂ r ≤
            4 * objective c x := by
  haveI : Nonempty I := ⟨d (hcover r).choose⟩
  obtain ⟨c,hc⟩ := hb
  let H := univ.filter fun v => c (d (v,false)) = c (d (v,true))
  obtain ⟨W,hw,hmin,hu,hcov⟩ := (tree_cover_iff _ hall H).mp
    ⟨hr,tree_shore_lower _ hall H hc⟩
  exact twist_tree_tours d a ha hl t r L hnodup hdisj hcover hL W hw hu hmin c
    (fun v hv => hcov v (mem_filter.mpr ⟨mem_univ _,hv⟩))

include ha hl hnodup hdisj hcover hL in
theorem degree_square_tours
    (h3 : ∀ f : I → Bool, (∃ i j, f i ≠ f j) →
      3 ≤ (univ.filter fun v => f (d (v,false)) ≠ f (d (v,true))).card)
    (h : (Function.Injective (fun v => ({d (v,false),d (v,true)} : Finset I)) ∧
        ∀ i, (univ.filter fun v => d (v,false) = i ∨ d (v,true) = i).card ≤ 17) ∨
      (∃ w : I → ℕ, (∀ v, w (d (v,false)) ≠ w (d (v,true))) ∧
        ∀ i, (descendingEdges (fun v => (d (v,false), d (v,true))) w i).card ≤ 11)) :
    ∃ x : X → X → ℝ, SubtourFeasible x ∧
      (∀ c : X → X → ℝ, (∀ i j, c i j = c j i) →
        objective c x = (∑ p, line c (L p)) + portSum r L (squareCaps a t) c / 2) ∧
      ∃ l₀ l₁ l₂, IsTour r l₀ ∧ IsTour r l₁ ∧ IsTour r l₂ ∧
        ∀ c : X → X → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
          (∀ i j k, c i k ≤ c i j + c j k) →
          pathCost c r l₀ r + pathCost c r l₁ r + pathCost c r l₂ r ≤
            4 * objective c x := by
  haveI : Nonempty I := ⟨d (hcover r).choose⟩
  have hall := connected_of_three_cut (fun v => (d (v,false), d (v,true))) h3
  apply covered_square_tours d a ha hl t r L hnodup hdisj hcover hL hall (three_cut_rank (fun v => (d (v,false), d (v,true))) h3)
  rcases h with ⟨hs,hd⟩ | ⟨w,hw,hd⟩
  · exact degree_tree_rank (fun v => (d (v,false), d (v,true))) hl hs hall hd
  exact descent_tree_rank (fun v => (d (v,false), d (v,true))) hall w hw hd

#print axioms covered_square_tours
#print axioms degree_square_tours

end
end RailBridge
