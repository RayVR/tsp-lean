import BundleExterior
import RailMatchingWalk
import CycleExpansion

/-!
# Four thirds for arbitrary bundles on a cubic graph

Start with a cubic graph of minimum cut three on more than two
vertices. Each incident edge gives one position in the cyclic order
at a vertex. Give that edge a nonempty bundle of paths. The two
ends can order the same paths independently. A single multiplier
works for every bundle size, order and nonnegative path length.
-/

namespace RailBridge.Bundle

open Finset Subdivision RailMixture FractionalCuts TSPRealTours
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {R : Equiv.Perm (I × Bool)}

/-- The list size depends only on the exterior triangles. The walks
have exact aggregate edge counts. The tours serve all symmetric metrics. -/
theorem cubic_bundle_tours (hR : ∀ p, p.1 ≠ (R p).1) (htri : ∀ p, R (R (R p)) = p)
    (h3 : ∀ f : I × Bool → Bool, (∀ p, f (R p) = f p) →
      PathSubtour.Nonconstant f →
      3 ≤ (univ.filter fun i => f (i,false) ≠ f (i,true)).card)
    (hsize : 3 < Fintype.card I) :
    ∃ n : ℕ, 0 < n ∧ ∀ {V : I → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
      (P : ∀ i, Bool → Equiv.Perm (V i)) (a : ∀ i, Bool → V i),
      (∀ i s (u : V i → Bool), PathSubtour.Nonconstant u →
        ∃ v, u v = true ∧ u (P i s v) = false) →
      ∀ {W : Type} [Fintype W] [DecidableEq W], 3 ≤ Fintype.card W →
      ∀ (r : W) (L : (Σ i, V i) → List W) (x : W → W → ℝ),
      (∀ w, ∃ e, w ∈ L e) → (∀ e, 1 ≤ (L e).length) → SubtourFeasible x →
      (∀ c : W → W → ℝ, (∀ u v, c u v = c v u) →
        objective c x = (∑ e, line c (L e)) + portSum r L (rotation R P a) c / 2) →
      EqualTours r x n ∧ ∃ F : Fin (3*n) → W → W → ℕ,
        (∀ j u v, F j u v = F j v u) ∧
        (∀ j g, PathSubtour.Nonconstant g → 2 ≤ railCut (F j) g ∧ Even (railCut (F j) g)) ∧
        ∀ u v, ((∑ j, F j u v : ℕ) : ℝ) = 4 * n * x u v := by
  obtain ⟨k,hk,J,hJ,c,hj,hu,hc,hm,hb⟩ := exterior hR htri h3 hsize
  haveI : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have hn : 0 < 2*k := by omega
  refine ⟨2*k,hn,?_⟩
  intro V _ _ P a h W _ _ hw r L x hl hs hx hv
  have hd := rotation_ne R P a hR h
  have hcover := hu.expand hj hR hc hm hb P a h
  have hwalk := walk_budget_of_split hl hs hd hx hv hcover
  exact ⟨hwalk.equalTours hw r hn,CyclePorts.exact_of_budget r L _ hx hv hn hwalk⟩

#print axioms cubic_bundle_tours

end
end RailBridge.Bundle
