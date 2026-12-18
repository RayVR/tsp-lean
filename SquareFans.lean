import TwoSelections
import SquarePhase

/-!
# Connect the labels through one outgoing rail at each square

At each square, the two edges from a specified outgoing rail reach
the two incoming rails. The selected outgoing arcs connect the squares.
-/

namespace RailBridge

open Finset RailMixture TSPRealTours

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
    (a b : Equiv.Perm (V × Bool)) (hb : ∀ v j, b (v,j) = a (v,!j))

include hb in
theorem fan_connected (s : V → Bool)
    (hs : Connected (fun u => (u, (a.symm (u,s u)).1)) univ) :
    let P := univ.filter fun i : V × Bool => i.2 = s i.1
    Connected (capEnds a b) (capSet false P ∪ capSet true P) := by
  intro P f hf
  let g := fun v => f (v,s v)
  have hi (v : V) (j : Bool) : f (a (v,j)) = g v := by
    have hmem : (v,s v) ∈ P := by simp [P]
    by_cases hj : j = s v
    · subst j
      exact (hf (false,v,s v) (mem_union_left _ (mem_capSet.mpr ⟨rfl,hmem⟩))).symm
    · have heq : j = !s v := (show ∀ x y : Bool, x ≠ y → x = !y by decide) j (s v) hj
      rw [heq, ← hb]
      exact (hf (true,v,s v) (mem_union_right _ (mem_capSet.mpr ⟨rfl,hmem⟩))).symm
  have hl (i) : f i = g (a.symm i).1 := by
    simpa using hi (a.symm i).1 (a.symm i).2
  have hc := hs g (fun u _ => hl (u,s u))
  intro i j
  rw [hl i,hl j]
  exact hc _ _

include hb in
theorem two_fans [Nonempty V] (h2 : TwoExits (fun i => (a.symm i).1)) :
    ∃ s : V → Bool,
      let P := univ.filter fun i : V × Bool => i.2 = s i.1
      Connected (capEnds a b) (capSet false P ∪ capSet true P) ∧
      Connected (capEnds a b) (capSet false Pᶜ ∪ capSet true Pᶜ) := by
  obtain ⟨s,hl,hr⟩ := two_selections _ h2
  refine ⟨s,fan_connected a b hb s hl,?_⟩
  have hcomp : (univ.filter fun i : V × Bool => i.2 = s i.1)ᶜ =
      univ.filter fun i : V × Bool => i.2 = !s i.1 := by
    ext i
    simp only [mem_compl, mem_filter, mem_univ, true_and]
    exact (show ∀ x y : Bool, x ≠ y ↔ x = !y by decide) _ _
  rw [hcomp]
  exact fan_connected a b hb (fun u => !s u) hr

#print axioms two_fans

end
end RailBridge
