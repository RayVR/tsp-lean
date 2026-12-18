import SquareFans

/-!
# Three tours from a circuit and even complementary cycles

The first walk takes the edges of the circuit. The next two walks
split those edges and use a common parity correction on the other cycles.
Each of the last two walks contains two edges at each square from its
selected outgoing rail to the two incoming rails.
-/

namespace RailBridge

open Finset RailMixture TSPRealTours

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
    (a b : Equiv.Perm (V × Bool)) (hb : ∀ v j, b (v,j) = a (v,!j))
variable {X : Type} [Fintype X] [DecidableEq X] [Nontrivial X]
    (r : X) (L : V × Bool → List X) (hcover : ∀ x, ∃ i, x ∈ L i)
    (hL : ∀ i, 2 ≤ (L i).length)

include hb hcover hL in
theorem square_circuit_tours [Nonempty V]
    (ha : ∀ g : V × Bool → Bool, PathSubtour.Nonconstant g →
      ∃ i, g i = true ∧ g (a i) = false)
    (h2 : TwoExits (fun i => (a.symm i).1))
    (θ : V × Bool → Bool) (hθ : ∀ i, θ (b i) ≠ θ i) :
    ∃ l₀ l₁ l₂, IsTour r l₀ ∧ IsTour r l₁ ∧ IsTour r l₂ ∧
      ∀ c : X → X → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j k, c i k ≤ c i j + c j k) →
        pathCost c r l₀ r + pathCost c r l₁ r + pathCost c r l₂ r ≤
          4 * portValue r c L a b (fun _ => false) (fun _ => true)
            (fun _ => false) (fun _ => true) := by
  obtain ⟨s,h₁,h₂⟩ := two_fans a b hb h2
  obtain ⟨T,Q,hP,hQ⟩ := square_phase a b hb θ hθ s
  let P := univ.filter fun i : V × Bool => i.2 = s i.1
  exact three_fixed_tours r L hcover hL a b ha (fun _ => false) (fun _ => true)
    (fun _ => false) (fun _ => true) univ T P Q P (by simp) (by simp) (by simp)
    hP hQ (connected_mono h₁ subset_union_left) (connected_mono h₂ subset_union_left)

#print axioms square_circuit_tours

end
end RailBridge
