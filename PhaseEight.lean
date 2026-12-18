import ZeroClassTour
import SquareAlternation
import SquareSlots
import EightWalk
import TripleStrength

/-!
# A tour of cost at most eight

The distance-three relation on the four positions of each parity
has a cycle in its complement. Deletion of empty positions gives
a closed walk of cost at most eight through all zero classes.
-/

namespace FractionalCuts
open Finset CutObjectives TSPRealTours HalfCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {x : V → V → ℝ}
    {d : V → V → ℕ} {p : V → Bool}

/-- An alternating cycle between the two classes gives a short tour. -/
theorem SubtourFeasible.eight_tour [Nonempty V] (hx : SubtourFeasible x)
    (hs : ∀ u v, d u v = d v u) (hd : ∀ u, d u u = 0)
    (ht : ∀ u v w, d u w ≤ d u v + d v w)
    (hp : ∀ u v, d u v % 2 = if p u = p v then 0 else 1)
    (b₀ : ℝ)
    (hlarge : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card → b₀ ≤ cutWeight x S)
    (hf : objective (fun u v ↦ (d u v : ℝ)) x < 10)
    (hthree : objective (fun u v ↦ (d u v : ℝ)) x < (2 + b₀ / 2) * 3) :
    ∃ a l, IsTour a l ∧ pathCost (fun i j => (d i j : ℝ)) a l a ≤ 8 := by
  obtain ⟨a,hA,ha,hca⟩ := phase_slots hx hs hd ht hp hf false
  obtain ⟨b,hB,hb,hcb⟩ := phase_slots hx hs hd ht hp hf true
  have hR := hx.square_rules hs hd ht hp a b hA hB ha hb b₀ hlarge hf hthree
  obtain ⟨T,hT,h₃,h₄,h₄'⟩ := hx.complete_slots hs hd ht hp hf a b hA hB ha hb hR
  obtain ⟨f,g,hfg⟩ := square_alternation T hT.row hT.col hT.rect hT.hex
  have hmax := hx.phase_diameter_four hs hd ht hp hf
  have hcover (z : V) : ∃ i v, (a (f i) = some v ∨ b (g i) = some v) ∧ d z v = 0 := by
    cases hz : p z
    · obtain ⟨j,v,hv,he⟩ := hca z hz
      exact ⟨f.symm j,v,Or.inl (by simpa using hv),he⟩
    obtain ⟨j,v,hv,he⟩ := hcb z hz
    exact ⟨g.symm j,v,Or.inr (by simpa using hv),he⟩
  have hne : ∃ i v, a (f i) = some v ∨ b (g i) = some v := by
    obtain ⟨z⟩ := ‹Nonempty V›
    obtain ⟨i,v,hi,-⟩ := hcover z
    exact ⟨i,v,hi⟩
  have hac (i u v) (hi : a (f i) = some u) (hj : a (f (i+1)) = some v) : d u v ≤ 2 := by
    have hpar := hp u v
    simp only [hA _ _ hi,hA _ _ hj,if_true] at hpar
    by_contra! h
    have he : d u v = 4 := by have := hmax u v; omega
    exact (hfg i).1 ((h₄ _ _ ⟨u,v,hi,hj,he⟩ _).mpr (hfg i).2)
  have hbc (i u v) (hi : b (g i) = some u) (hj : b (g (i+1)) = some v) : d u v ≤ 2 := by
    have hpar := hp u v
    simp only [hB _ _ hi,hB _ _ hj,if_true] at hpar
    by_contra! h
    have he : d u v = 4 := by have := hmax u v; omega
    exact (hfg i).2 ((h₄' _ _ ⟨u,v,hi,hj,he⟩ _).mpr (hfg (i+1)).1)
  have hcross (i j u v) (hi : a (f i) = some u) (hj : b (g j) = some v) :
      d u v ≤ 3 ∧ (¬ T (f i) (g j) → d u v ≤ 1) := by
    have hpar := hp u v
    simp [hA _ _ hi,hB _ _ hj] at hpar
    have := hmax u v
    refine ⟨by omega,?_⟩
    intro hn
    by_contra! h
    exact hn (h₃ _ _ ⟨u,v,hi,hj,by omega⟩)
  have h1 (i u v) (hi : a (f i) = some u ∨ a (f (i+1)) = some u)
      (hj : b (g i) = some v) : d u v ≤ 1 := by
    rcases hi with hi | hi
    · exact (hcross _ _ _ _ hi hj).2 (hfg i).1
    exact (hcross _ _ _ _ hi hj).2 (hfg i).2
  obtain ⟨r,l,hl,hcost⟩ := eight_walk d (a ∘ f) (b ∘ g) hs hd hmax hne hac hbc
    (fun i j u v hi hj => (hcross i j u v hi hj).1) h1
  obtain ⟨w,htour,hw⟩ := zero_class_tour d hs hd ht r l (by
    intro z
    obtain ⟨i,v,hv,hz⟩ := hcover z
    exact ⟨v,hl i v hv,hz⟩)
  exact ⟨r,w,htour,hw.trans hcost⟩


#print axioms SubtourFeasible.eight_tour
end
end FractionalCuts
