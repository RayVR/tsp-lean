import BlockCovers.Incidences
import BlockCovers.Transport
import DirectedProjection
import TourArcs

/-!
# Fixed tours from disjoint blocks

It suffices for one endpoint of each edge to belong to a block.
The input graph can use any names for its edges and cities.
-/

namespace RailBridge.SixBlock.Cover
open Finset Uniform
noncomputable section

open Branch Paired PairRank CycleMixture FractionalCuts TSPRealTours
open scoped Classical

variable {V E B : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype B] {g : E → V × V} {S : B → Finset V}

/-- One list for all symmetric metrics. The savings apply separately
to internal edges and to direct links between blocks. -/
def Fixed (g : E → V × V) (S : B → Finset V) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∀ r, ∃ L : Fin (48 * N) → List V, (∀ i, IsTour r (L i)) ∧
    ∀ c : V → V → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
      (∀ i j, 0 ≤ c i j) → (∀ i j k, c i k ≤ c i j + c j k) →
      let w e := c (g e).1 (g e).2
      (∑ i, pathCost c r (L i) r) / (48 * N) ≤
        4/3 * objective c (graphPoint 4 g) - (∑ e : Internal g S, w e.2.val) / 96 -
          (∑ e : Direct g S, w e.val) / 12

theorem covered_tours [Nontrivial B]
    (hg : Quartic g) (hl : ∀ e, (g e).1 ≠ (g e).2) (h6 : SixCuts g)
    (hu : ∀ i j v, v ∈ S i → v ∈ S j → i = j)
    (hc : ∀ e, ∃ i, (g e).1 ∈ S i ∨ (g e).2 ∈ S i)
    (hv : ∀ i, Available g (S i)) :
    SubtourFeasible (graphPoint 4 g) ∧ Fixed g S := by
  choose q k m T hk ht using hv
  obtain ⟨a,ha⟩ := wiring hg hl hu hc q
  let G := junctions a (fun i => paidGraph g (S i)) (fun i => sockets (q i))
  let φ := Equiv.ofBijective _ (city_bijective hu)
  let ψ := Equiv.ofBijective _ (edge_bijective hg hu hc)
  have he : ∀ e, Prod.map φ φ (G e) = g (ψ e) ∨ Prod.map φ φ (G e) = (g (ψ e)).swap :=
    endpoints hg hc q a ha
  obtain ⟨_,s,h⟩ := independent_tours (mapped_six he h6)
    (fun i e h => hl e.val (congrArg Subtype.val h))
    (fun i => degree hg hl (q i)) ht hk
  let H := baseSix (reroute_links a s)
  let N := (allCycles H).card
  let p : Fin (48 * N) ≃ Samples H × Bool := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_prod,samples_card,Fintype.card_bool]
    unfold N
    ring)
  refine ⟨hg.feasible hl,N,card_allCycles_pos H,?_⟩
  intro v
  obtain ⟨r,rfl⟩ := φ.surjective v
  obtain ⟨L,hL,hcL⟩ := h r
  refine ⟨fun i => (L (p i)).map φ,fun i => SelectedCutTours.isTour_map_equiv φ.symm
    (hL (p i)),fun c cs cz cn ct => ?_⟩
  let C u v := c (φ u) (φ v)
  have cs' (i j) : C i j = C j i := cs _ _
  have ht' := hcL C cs' (fun i => cz _) (fun i j => cn _ _) (fun i j k => ct _ _ _)
  have hh : objective C (graphPoint 4 G) = objective c (graphPoint 4 g) := by
    rw [graphPoint_cost 4 G _ cs',graphPoint_cost 4 g _ cs]
    exact congrArg (fun x : ℝ => (2 / (4 : ℕ)) * x) (mapped_sum he c cs)
  dsimp only at ht' ⊢
  simp only [DirectedProjection.pathCost_map]
  rw [Equiv.sum_comp p (fun j => pathCost C r (L j) r),← hh]
  have hd (e : Direct g S) :
      C (G (.inl (.inr e))).1 (G (.inl (.inr e))).2 = c (g e.val).1 (g e.val).2 := by
    have h₁ := congrArg Prod.snd (ha (.inl e,false))
    have h₂ := congrArg Prod.snd (ha (.inl e,true))
    exact congrArg₂ c h₁ h₂
  rw [← sum_congr (s₁ := univ) rfl (fun e _ => hd e)]
  exact ht'

#print axioms covered_tours

end
end RailBridge.SixBlock.Cover
