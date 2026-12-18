import TwistColors
import TwistCuts
import PermutationPoint

/-!
# A subtour point and three tours for squares with independent twists

Use three spanning trees with edge multiplicity at most two.
Only edges in none of the three trees require different colors at their ends.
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

include ha hl hnodup hdisj hcover hL in
theorem twist_point (W : Fin 3 → Finset V)
    (hw : ∀ s, Connected (fun v => (d (v,false), d (v,true))) (W s))
    (hu : ∀ v, ∃ s, v ∉ W s)
    (color : I → Fin 3)
    (hc : ∀ s, Connected (squareEnds (twistCorner a t) (fun v => decide (v ∈ W s))) univ)
    (hb : ∀ v, color (d (v,false)) = color (d (v,true)) → ∃ s, v ∈ W s) :
    ∃ x : X → X → ℝ, SubtourFeasible x ∧
      (∀ c : X → X → ℝ, (∀ i j, c i j = c j i) →
        objective c x = (∑ p, line c (L p)) + portSum r L (squareCaps a t) c / 2) ∧
      ∃ l₀ l₁ l₂, IsTour r l₀ ∧ IsTour r l₁ ∧ IsTour r l₂ ∧
        ∀ c : X → X → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
          (∀ i j k, c i k ≤ c i j + c j k) →
          pathCost c r l₀ r + pathCost c r l₁ r + pathCost c r l₂ r ≤
            4 * objective c x := by
  haveI : Nonempty (V × Bool) := ⟨(hcover r).choose⟩
  obtain ⟨x,hx,he⟩ := exists_factor_point r L hnodup hdisj hcover hL (squareCaps a t)
    (squareCaps_ne a t (twist_move d a ha hl W hw hu))
    (twist_four d a ha hl W hw hu t)
  have hg (p) : color (d (a p)) = color (d p) :=
    congrArg color ((ha _ _).mp Equiv.Perm.SameCycle.rfl.apply_left)
  obtain ⟨l₀,l₁,l₂,h₀,h₁,h₂,ht⟩ := twist_color_tours (color ∘ d) W hu hb a t hg hc
    r L hcover hL
  refine ⟨x,hx,he,l₀,l₁,l₂,h₀,h₁,h₂,?_⟩
  intro c hs hz htri
  rw [he c hs]
  exact ht c hs hz htri

include ha hl hnodup hdisj hcover hL in
theorem twist_tree_tours (W : Fin 3 → Finset V)
    (hw : ∀ s, Connected (fun v => (d (v,false), d (v,true))) (W s))
    (hu : ∀ v, ∃ s, v ∉ W s)
    (hmin : ∀ s, ∀ P ⊆ W s, Connected (fun v => (d (v,false), d (v,true))) P → W s ⊆ P)
    (color : I → Fin 3)
    (hb : ∀ v, color (d (v,false)) = color (d (v,true)) → ∃ s, v ∈ W s) :
    ∃ x : X → X → ℝ, SubtourFeasible x ∧
      (∀ c : X → X → ℝ, (∀ i j, c i j = c j i) →
        objective c x = (∑ p, line c (L p)) + portSum r L (squareCaps a t) c / 2) ∧
      ∃ l₀ l₁ l₂, IsTour r l₀ ∧ IsTour r l₁ ∧ IsTour r l₂ ∧
        ∀ c : X → X → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
          (∀ i j k, c i k ≤ c i j + c j k) →
          pathCost c r l₀ r + pathCost c r l₁ r + pathCost c r l₂ r ≤
            4 * objective c x := by
  apply twist_point d a ha hl t r L hnodup hdisj hcover hL W hw hu color _ hb
  intro s
  obtain ⟨P,hp,hj,hc⟩ := twist_tree a t d ha (W s) (hw s)
  rwa [Subset.antisymm (hmin s P hp hj) hp]

include ha hl hnodup hdisj hcover hL in
theorem twist_proper_tours (W : Fin 3 → Finset V)
    (hw : ∀ s, Connected (fun v => (d (v,false), d (v,true))) (W s))
    (hu : ∀ v, ∃ s, v ∉ W s)
    (color : I → Fin 3) (hd : ∀ v, color (d (v,false)) ≠ color (d (v,true))) :
    ∃ x : X → X → ℝ, SubtourFeasible x ∧
      (∀ c : X → X → ℝ, (∀ i j, c i j = c j i) →
        objective c x = (∑ p, line c (L p)) + portSum r L (squareCaps a t) c / 2) ∧
      ∃ l₀ l₁ l₂, IsTour r l₀ ∧ IsTour r l₁ ∧ IsTour r l₂ ∧
        ∀ c : X → X → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
          (∀ i j k, c i k ≤ c i j + c j k) →
          pathCost c r l₀ r + pathCost c r l₁ r + pathCost c r l₂ r ≤
            4 * objective c x := by
  choose P hp hj hc using fun s => twist_tree a t d ha (W s) (hw s)
  have hn (v) : ∃ s, v ∉ P s := by
    obtain ⟨s,hs⟩ := hu v
    exact ⟨s,fun h => hs (hp s h)⟩
  exact twist_point d a ha hl t r L hnodup hdisj hcover hL P hj hn color hc
    (fun v h => (hd v h).elim)

#print axioms twist_tree_tours
#print axioms twist_proper_tours

end
end RailBridge
