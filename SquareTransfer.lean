import ExceptSquares
import SquareRepair
import SquareFans

/-!
# Three tours with a transfer at one square

The exceptional square can meet two odd cycles of the second pairing.
Give one more edge of the first pairing to the third walk.
Each choice of the common correction gives the required degrees.
One choice also connects the second walk.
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
theorem square_one_transfer_tours [Nonempty V]
    (ha : ∀ g : V × Bool → Bool, PathSubtour.Nonconstant g →
      ∃ i, g i = true ∧ g (a i) = false)
    (h2 : TwoExits (fun i => (a.symm i).1)) (hl : ∀ i, (a i).1 ≠ i.1)
    (z : V) (he : ∀ i, Even (((orbit b i).filter fun j => j.1 ≠ z).card)) :
    ∃ l₀ l₁ l₂, IsTour r l₀ ∧ IsTour r l₁ ∧ IsTour r l₂ ∧
      ∀ c : X → X → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j k, c i k ≤ c i j + c j k) →
        pathCost c r l₀ r + pathCost c r l₁ r + pathCost c r l₂ r ≤
          4 * portValue r c L a b (fun _ => false) (fun _ => true)
            (fun _ => false) (fun _ => true) := by
  obtain ⟨s,h₁,h₂⟩ := two_fans a b hb h2
  obtain ⟨T,Q,hP,hQ⟩ := outside_parity a b hb s {z} (by simpa using he)
  let F := univ.filter fun i : V × Bool => i.2 = s i.1
  let P := univ.filter fun i : V × Bool => i.2 = s i.1 ∧ i.1 ∉ ({z} : Finset V)
  have hsub : Fᶜ ⊆ Pᶜ := by
    intro i
    simp [F,P]
    tauto
  have hc : Connected (capEnds a b) (capSet false Pᶜ ∪ capSet true Fᶜ) := by
    apply connected_mono h₂
    refine union_subset_union ?_ Subset.rfl
    intro e he'
    obtain ⟨hf,hi⟩ := mem_capSet.mp he'
    exact mem_capSet.mpr ⟨hf,hsub hi⟩
  rcases square_repair a b hb h2 hl s z Q h₁ with h | h
  · exact three_fixed_tours r L hcover hL a b ha (fun _ => false) (fun _ => true)
      (fun _ => false) (fun _ => true) univ T P Q F (by simp) (by simp) (by simp)
      hP (fun f => (hQ f).1) h (connected_mono hc subset_union_left)
  · exact three_fixed_tours r L hcover hL a b ha (fun _ => false) (fun _ => true)
      (fun _ => false) (fun _ => true) univ T P Qᶜ F (by simp) (by simp) (by simp)
      hP (fun f => (hQ f).2) h (connected_mono hc subset_union_left)

#print axioms square_one_transfer_tours

end
end RailBridge
