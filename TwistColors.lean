import TwistLinks

/-!
# Three walks when only edges without switches require distinct colors

Suppose one walk has a switch and the two ends have its color.
Give that walk two copies of each cross edge.
Thus only edges without switches need two distinct colors.
-/

namespace RailBridge

open Finset RailMixture TSPRealTours

noncomputable section

variable {V : Type} [DecidableEq V]
    (g : V × Bool → Fin 3) (P : Fin 3 → Finset V)
    (hu : ∀ v, ∃ s, v ∉ P s)
    (hb : ∀ v, g (v,false) = g (v,true) → ∃ s, v ∈ P s)

include hu hb in
theorem twist_choice (v : V) :
    ∃ (k : Fin 3) (m : Bool), (∀ j, m → g (v,j) = k) ∧
      if m then (∀ s, v ∈ P s ↔ k = s)
      else v ∉ P k ∧ ∀ s, k ≠ s → v ∉ P s → ∃ j, g (v,j) = s := by
  by_cases h : g (v,false) = g (v,true)
  · let z := g (v,false)
    have he (j) : g (v,j) = z := by cases j; exact rfl; exact h.symm
    by_cases hr : ∃ r, v ∈ P r ∧ r ≠ z
    · obtain ⟨r,hr,hz⟩ := hr
      let f : V × Bool → Fin 3 := fun p => if p.2 then r else z
      obtain ⟨k,hk,hf⟩ := assign_pair f P hu v (by exact hz.symm)
      refine ⟨k,false,by simp,?_⟩
      simp only [Bool.false_eq_true, if_false]
      refine ⟨hk,fun s hks hs => ?_⟩
      obtain ⟨j,hj⟩ := hf s hks hs
      cases j
      · exact ⟨false,hj⟩
      change r = s at hj
      exact (hs (hj ▸ hr)).elim
    push_neg at hr
    obtain ⟨r,hv⟩ := hb v h
    refine ⟨z,true,fun j _ => he j,?_⟩
    simp only [if_true]
    intro s
    exact ⟨fun hs => (hr s hs).symm, fun hzs => (hr r hv).trans hzs ▸ hv⟩
  obtain ⟨k,hk,hg⟩ := assign_pair g P hu v h
  exact ⟨k,false,by simp,by simpa only [Bool.false_eq_true,if_false] using And.intro hk hg⟩

variable [Fintype V] (a : Equiv.Perm (V × Bool)) (t : V × Bool → Bool)
    (hg : ∀ p, g (a p) = g p)
    (hc : ∀ s, Connected (squareEnds (twistCorner a t) (fun v => decide (v ∈ P s))) univ)

variable {X : Type} [Fintype X] [DecidableEq X] [Nontrivial X]
    (r : X) (L : V × Bool → List X) (hcover : ∀ x, ∃ i, x ∈ L i)
    (hL : ∀ i, 2 ≤ (L i).length)

include hu hb hg hc hcover hL in
theorem twist_color_tours :
    ∃ l₀ l₁ l₂, IsTour r l₀ ∧ IsTour r l₁ ∧ IsTour r l₂ ∧
      ∀ c : X → X → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j k, c i k ≤ c i j + c j k) →
        pathCost c r l₀ r + pathCost c r l₁ r + pathCost c r l₂ r ≤
          4 * ((∑ p, line c (L p)) + portSum r L (squareCaps a t) c / 2) := by
  choose k m hm hk using twist_choice g P hu hb
  exact twist_schedule a t g hg k m (fun p => hm p.1 p.2) P hc hk r L hcover hL

#print axioms twist_color_tours

end
end RailBridge
