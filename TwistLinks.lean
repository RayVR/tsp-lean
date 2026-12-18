import TwistTree

/-!
# Connections after a change of pair

One direct edge and the two cross edges connect all four labels.
A walk that must change its pair can thus keep its connections.
-/

namespace RailBridge

open Finset RailMixture TSPRealTours

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
    (a : Equiv.Perm (V × Bool)) (t : V × Bool → Bool)
    (g : V × Bool → Fin 3) (hg : ∀ p, g (a p) = g p)
    (k : V → Fin 3) (m : V → Bool) (hm : ∀ p : V × Bool, m p.1 → g p = k p.1)
    (P : Fin 3 → Finset V)
    (hc : ∀ s, Connected (squareEnds (twistCorner a t) (fun v => decide (v ∈ P s))) univ)
    (hk : ∀ v, if m v then ∀ s, v ∈ P s ↔ k v = s
      else v ∉ P (k v) ∧ ∀ s, k v ≠ s → v ∉ P s → ∃ j, g (v,j) = s)

include hc hk in
theorem twist_links (s : Fin 3) :
    Connected (fun j : (V × Bool) × Bool => (j.1, (squareCaps a t j).1))
      (squareEdges a t
      (fun p => if m p.1 then k p.1 != s else (k p.1 == s) ^^ (g p == s))
      (fun p => !m p.1 && (k p.1 != s)) ∪
      squareEdges a t
      (fun p => !m p.1 && (k p.1 == s) && (g p == s))
      (fun p => m p.1 && (k p.1 == s))) := by
  intro f hf
  have hrow (v : V) (j : Bool) (h : if m v then k v ≠ s else k v = s ∨ g (v,j) = s) :
      f (twistCorner a t v j false) = f (twistCorner a t v j true) := by
    have h' := hf (sidePort a t (v,j) false) (by
      cases he : m v <;> by_cases h₁ : k v = s <;> by_cases h₂ : g (v,j) = s <;> simp [h₁,h₂,he] at h ⊢)
    simp only [squareCaps_left] at h'
    cases j
    · exact h'
    exact h'.symm
  have hcol (v : V) (b : Bool) (h : if m v then k v = s else k v ≠ s) :
      f (twistCorner a t v false b) = f (twistCorner a t v true b) := by
    have h' := hf (sidePort a t (v,!b) true) (by
      cases he : m v <;> by_cases h₁ : k v = s <;> simp [h₁,he] at h ⊢)
    simp only [squareCaps_right] at h'
    cases b
    · exact h'.symm
    exact h'
  apply hc s f
  rintro ⟨v,b⟩ _
  have hx := hk v
  by_cases hv : v ∈ P s
  · simp only [squareEnds,decide_eq_true hv,if_true]
    apply hcol v b
    split at hx
    · rw [if_pos ‹m v = true›]
      exact (hx s).mp hv
    rw [if_neg ‹¬ m v = true›]
    exact fun h => hx.1 (h.symm ▸ hv)
  simp only [squareEnds,decide_eq_false hv,Bool.false_eq_true, if_false]
  by_cases he' : m v
  · rw [if_pos he'] at hx
    exact hrow v b (by simpa [he',← hx] using hv)
  rw [if_neg he'] at hx
  by_cases h : k v = s
  · exact hrow v b (by simp [he',h])
  obtain ⟨j,hj⟩ := hx.2 s h hv
  have he := hrow v j (by simp [he',hj])
  have h₀ := hcol v false (by simp [he',h])
  have h₁ := hcol v true (by simp [he',h])
  cases j <;> cases b <;> first | exact he | exact h₀.trans (he.trans h₁.symm) |
    exact h₀.symm.trans (he.trans h₁)

variable {X : Type} [Fintype X] [DecidableEq X] [Nontrivial X]
    (r : X) (L : V × Bool → List X) (hcover : ∀ x, ∃ i, x ∈ L i)
    (hL : ∀ i, 2 ≤ (L i).length)

include hg hm hc hk hcover hL in
theorem twist_schedule :
    ∃ l₀ l₁ l₂, IsTour r l₀ ∧ IsTour r l₁ ∧ IsTour r l₂ ∧
      ∀ c : X → X → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j k, c i k ≤ c i j + c j k) →
        pathCost c r l₀ r + pathCost c r l₁ r + pathCost c r l₂ r ≤
          4 * ((∑ p, line c (L p)) + portSum r L (squareCaps a t) c / 2) := by
  exact twist_tours a t g hg k m hm r L hcover hL (twist_links a t g k m P hc hk)

#print axioms twist_schedule

end
end RailBridge
