import SquareSchedule
import SquareConnect

/-!
# Three connected sets of permitted switches

At a square, two colors occur on the two direct edges.
Give the direct pair to the third color if it has no switch at this square.
If it has a switch, give the direct pair to a walk without a switch.
-/

namespace RailBridge

open Finset RailMixture TSPRealTours

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
    (a b : Equiv.Perm (V × Bool)) (hb : ∀ v j, b (v,j) = a (v,!j))

omit [Fintype V] [DecidableEq V] in
private theorem assign_pair (g : V × Bool → Fin 3)
    (hd : ∀ v, g (v,false) ≠ g (v,true)) (P : Fin 3 → Finset V)
    (hu : ∀ v, ∃ t, v ∉ P t) (v : V) :
    ∃ k, v ∉ P k ∧ ∀ t, k ≠ t → v ∉ P t → ∃ j, g (v,j) = t := by
  have hthree : ∀ x y : Fin 3, x ≠ y → ∃ z : Fin 3, ∀ t, z ≠ t → x = t ∨ y = t := by
    decide
  obtain ⟨z,hz⟩ := hthree _ _ (hd v)
  have hx (t) (ht : z ≠ t) : ∃ j, g (v,j) = t := by
    rcases hz t ht with h | h
    · exact ⟨false,h⟩
    exact ⟨true,h⟩
  by_cases hv : v ∈ P z
  · obtain ⟨k,hk⟩ := hu v
    exact ⟨k,hk,fun t _ ht => hx t (fun he => ht (he ▸ hv))⟩
  exact ⟨z,hv,fun t ht _ => hx t ht⟩

variable {X : Type} [Fintype X] [DecidableEq X] [Nontrivial X]
    (r : X) (L : V × Bool → List X) (hcover : ∀ x, ∃ i, x ∈ L i)
    (hL : ∀ i, 2 ≤ (L i).length)

include hb hcover hL in
theorem square_color_tours [Nonempty V]
    (g : V × Bool → Fin 3) (hg : ∀ i, g (a i) = g i)
    (hd : ∀ v, g (v,false) ≠ g (v,true))
    (W : Fin 3 → Finset V)
    (hw : ∀ t, ∀ f : V × Bool → Bool, (∀ i, f i = f (a i)) →
      (∀ v ∈ W t, f (v,false) = f (v,true)) → ∀ i j, f i = f j)
    (hu : ∀ v, ∃ t, v ∉ W t) :
    ∃ l₀ l₁ l₂, IsTour r l₀ ∧ IsTour r l₁ ∧ IsTour r l₂ ∧
      ∀ c : X → X → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j k, c i k ≤ c i j + c j k) →
        pathCost c r l₀ r + pathCost c r l₁ r + pathCost c r l₂ r ≤
          4 * portValue r c L a b (fun _ => false) (fun _ => true)
            (fun _ => false) (fun _ => true) := by
  choose P hp hc using fun t => square_connect a b hb (W t) (hw t)
  have hu' (v) : ∃ t, v ∉ P t := by
    obtain ⟨t,ht⟩ := hu v
    exact ⟨t,fun h => ht (hp t h)⟩
  choose k hk using assign_pair g hd P hu'
  exact scheduled_tours a b hb r L hcover hL g hg P k hc hk

#print axioms square_color_tours

end
end RailBridge
