import SquareColors
import SquareCutPair
import SquareObjective

/-!
# A subtour point and three tours from the cycle colors

The switch sets connect the cycles after the deletion of one arbitrary square.
Thus no direct edge is a loop. Different colors exclude loops on the other pair.
-/

namespace RailBridge

open Finset RailMixture TSPRealTours

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
    (a b : Equiv.Perm (V × Bool)) (hb : ∀ v j, b (v,j) = a (v,!j))

open FractionalCuts

variable {X : Type} [Fintype X] [DecidableEq X] [Nontrivial X]
    (r : X) (L : V × Bool → List X) (hcover : ∀ x, ∃ i, x ∈ L i)
    (hL : ∀ i, 2 ≤ (L i).length)

include hb hcover hL in
theorem square_color_point [Nonempty V]
    (hnodup : ∀ i, (L i).Nodup) (hdisj : ∀ i j, i ≠ j → (L i).Disjoint (L j))
    (g : V × Bool → Fin 3) (hg : ∀ i, g (a i) = g i)
    (hd : ∀ v, g (v,false) ≠ g (v,true))
    (W : Fin 3 → Finset V)
    (hw : ∀ t, ∀ f : V × Bool → Bool, (∀ i, f i = f (a i)) →
      (∀ v ∈ W t, f (v,false) = f (v,true)) → ∀ i j, f i = f j)
    (hu : ∀ v, ∃ t, v ∉ W t) :
    ∃ x : X → X → ℝ, SubtourFeasible x ∧
      (∀ c : X → X → ℝ, (∀ i j, c i j = c j i) →
        objective c x = directedSquareValue a r L c) ∧
      ∃ l₀ l₁ l₂, IsTour r l₀ ∧ IsTour r l₁ ∧ IsTour r l₂ ∧
        ∀ c : X → X → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
          (∀ i j k, c i k ≤ c i j + c j k) →
          pathCost c r l₀ r + pathCost c r l₁ r + pathCost c r l₂ r ≤
            4 * objective c x := by
  have hn (i) : a i ≠ i := by
    intro h
    obtain ⟨t,ht⟩ := hu i.1
    let f : V × Bool → Bool := fun j => decide (j = i)
    have hf (j) : f j = f (a j) := by
      have he : a j = i ↔ j = i := by
        calc
          _ ↔ a j = a i := by rw [h]
          _ ↔ _ := a.injective.eq_iff
      simp [f,he]
    have hv (v) (he : v ∈ W t) : f (v,false) = f (v,true) := by
      have hv' (j) : (v,j) ≠ i := fun hx => ht ((congrArg Prod.fst hx : v = i.1) ▸ he)
      simp [f,hv']
    have := hw t f hf hv (i.1,false) (i.1,true)
    rcases i with ⟨v,_|_⟩ <;> simp [f] at this
  have hn' (i) : b i ≠ i := by
    rintro he
    have hx := congrArg g he
    rw [hb i.1 i.2,hg] at hx
    rcases i with ⟨v,_|_⟩ <;> simp [hd v,(hd v).symm] at hx
  have hfour := square_color_cut a b hb g hg hd W hw hu
  obtain ⟨x,hx,hcost⟩ := exists_port_point r L hnodup hdisj hcover hL a b
    (fun _ => false) (fun _ => true) (fun _ => false) (fun _ => true)
    (by intros; ring) hn hn' hfour
  obtain ⟨l₀,l₁,l₂,h₀,h₁,h₂,ht⟩ := square_color_tours a b hb r L hcover hL g hg hd W hw hu
  refine ⟨x,hx,fun c hs => (hcost c hs).trans (directed_square_value a r L a b
    (fun _ => rfl) hb c),l₀,l₁,l₂,h₀,h₁,h₂,?_⟩
  intro c hs hz htri
  rw [hcost c hs]
  exact ht c hs hz htri

#print axioms square_color_point

end
end RailBridge
