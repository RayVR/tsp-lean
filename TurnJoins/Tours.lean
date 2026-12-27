import TurnJoins.Walks

/-!
# Tours for a tree of bipartite pieces

One multiplier for the rotation works for all lengths of all paths.
The cost bound saves one use per 1200 tours on each cap edge, with
no loss for the number of four-edge joins.
-/

namespace RailBridge.FactorSwap
open Finset Uniform Paired PairRank CycleMixture Subdivision Subdivision.LineCore Chords
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {R : Equiv.Perm (I × Bool)} {z : I → Bool}
open scoped Classical

theorem TenPieces.rotation (h : TenPieces (edge R)) (hR : ∀ p, p.1 ≠ (R p).1) :
    ∃ m : ℕ, 0 < m ∧ ∃ f : Fin (3*(800*m)) → I × Bool → ℕ,
      SplitRows R 2 f ∧ (∀ i, portTotal R f i = 2*(800*m)) ∧
      ∀ e, (∑ j, f j e) ≤ 1598*m := by
  have hd (v) : (star (edge R) v).card = 4 := by
    unfold edge
    rw [rotation_star hR]
    exact (LineCore.split hR v).2.2.2.2
  obtain ⟨m,hm,f,he,hc,hu,hb,ht⟩ := h.walks hd hR
    (fun v => (v,false)) (fun v => R.symm (v,false)) (rotation_pair hR)
  obtain ⟨hf,hp⟩ := split_of_turns hR he hc hu
    (fun p => (hb p).trans (by omega)) (fun v => by rw [ht]; omega)
  exact ⟨m,hm,f,hf,hp,hb⟩

/-- One distribution of changes for every column and every price. -/
theorem TenPieces.changes (h : TenPieces (edge R)) (hR : ∀ p, p.1 ≠ (R p).1) (hr : Single R) :
    ∃ m : ℕ, 0 < m ∧ ∃ D : Fin (3*(800*m)) → Finset I,
      (∀ i, (univ.filter fun j => i ∈ D j).card = 1600*m) ∧
      ∀ U, Columns R U → ∀ w : I × Bool → ℝ, (∀ p, 0 ≤ w p) →
        (∑ j, cheaper R U w (D j)) ≤ 1598*m * ∑ p, w p := by
  letI : Nonempty I := h.inhabited
  obtain ⟨m,hm,f,hf,ht,hb⟩ := h.rotation hR
  exact ⟨m,hm,changes_of_rows hR hf ht hb hr⟩

open TSPRealTours RailMixture FractionalCuts

/-- Fix the number of tours before the choice of the cities, paths
and lengths. Fix the tours before the choice of the metric. -/
theorem TenPieces.tours (h : TenPieces (edge R)) (hR : ∀ p, p.1 ≠ (R p).1) :
    ∃ m : ℕ, 0 < m ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
      {L : I → List V} (r : V), (∀ v, ∃ i, v ∈ L i) → (∀ i, 1 ≤ (L i).length) →
      ∀ {x : V → V → ℝ}, (∀ c : V → V → ℝ, (∀ u v, c u v = c v u) →
        objective c x = (∑ i, line c (L i)) + portSum r L R c / 2) →
      ∃ l : Fin (3*(800*m)) → List V, (∀ j, IsTour r (l j)) ∧
        ∀ c : V → V → ℝ, (∀ u v, c u v = c v u) → (∀ u, c u u = 0) →
          (∀ u v, 0 ≤ c u v) → (∀ u v z, c u z ≤ c u v + c v z) →
          (∑ j, pathCost c r (l j) r) ≤ 3200*m * objective c x - 2*m * portSum r L R c := by
  obtain ⟨m,hm,f,hf,ht,hb⟩ := h.rotation hR
  refine ⟨m,hm,?_⟩
  intro V _ _ _ L r hcover hL x hv
  exact tours_of_rows hR hf ht hb r hcover hL hv

#print axioms TenPieces.rotation
#print axioms TenPieces.changes
#print axioms TenPieces.tours


end
end RailBridge.FactorSwap
