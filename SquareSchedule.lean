import ColorTours

/-!
# Three switches and the choice of a direct pair

Use the direct pair in one walk at each square. Use the other pair in the other two walks.
In a walk with the other pair, one more direct edge connects all four rails.
-/

namespace RailBridge

open Finset RailMixture TSPRealTours

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
    (a b : Equiv.Perm (V × Bool)) (hb : ∀ v j, b (v,j) = a (v,!j))

omit [Fintype V] [DecidableEq V] in
include hb in
private theorem schedule_perm (k : V → Fin 3) (t : Fin 3) :
    ∃ m : Equiv.Perm (V × Bool), ∀ i, m i = if k i.1 = t then a i else b i := by
  let swap : V × Bool → V × Bool := fun i => if k i.1 = t then i else (i.1,!i.2)
  have hinv : Function.Involutive swap := by
    rintro ⟨v,j⟩
    by_cases h : k v = t <;> simp [swap,h]
  refine ⟨(hinv.toPerm).trans a,?_⟩
  rintro ⟨v,j⟩
  change a (swap (v,j)) = _
  by_cases h : k v = t <;> simp [swap,h,hb]

omit [Fintype V] [DecidableEq V] in
include hb in
private theorem direct_at (g : V × Bool → Fin 3) (v : V) (t : Fin 3)
    (f : V × Bool → Bool)
    (ha : ∀ i, g i = t → f i = f (a i))
    (hc : ∀ j, f (v,j) = f (b (v,j))) (h : ∃ j, g (v,j) = t) (j : Bool) :
    f (v,j) = f (a (v,j)) := by
  obtain ⟨k,hk⟩ := h
  have hx := ha _ hk
  have hy (i) : f (v,i) = f (a (v,!i)) := by simpa [hb] using hc i
  cases k <;> cases j <;> first | exact hx | exact (hy _).trans (hx.symm.trans (hy _))

variable {X : Type} [Fintype X] [DecidableEq X] [Nontrivial X]
    (r : X) (L : V × Bool → List X) (hcover : ∀ x, ∃ i, x ∈ L i)
    (hL : ∀ i, 2 ≤ (L i).length)

include hb hcover hL in
theorem scheduled_tours (g : V × Bool → Fin 3) (hg : ∀ i, g (a i) = g i)
    (P : Fin 3 → Finset V) (k : V → Fin 3)
    (hc : ∀ t, ∀ f : V × Bool → Bool,
      (∀ i, f i = f (if i.1 ∈ P t then b i else a i)) → ∀ i j, f i = f j)
    (hk : ∀ v, v ∉ P (k v) ∧
      ∀ t, k v ≠ t → v ∉ P t → ∃ j, g (v,j) = t) :
    ∃ l₀ l₁ l₂, IsTour r l₀ ∧ IsTour r l₁ ∧ IsTour r l₂ ∧
      ∀ c : X → X → ℝ, (∀ i j, c i j = c j i) → (∀ i, c i i = 0) →
        (∀ i j k, c i k ≤ c i j + c j k) →
        pathCost c r l₀ r + pathCost c r l₁ r + pathCost c r l₂ r ≤
          4 * portValue r c L a b (fun _ => false) (fun _ => true)
            (fun _ => false) (fun _ => true) := by
  choose m hm using fun t => schedule_perm a b hb k t
  refine color_tours r L hcover hL a b m (fun i => k i.1) g hm hg ?_
  intro t f hf ha
  apply hc t f
  rintro ⟨v,j⟩
  by_cases h : k v = t
  · have hv : v ∉ P t := h ▸ (hk v).1
    simpa [hm,h,hv] using hf (v,j)
  have hcross (l) : f (v,l) = f (b (v,l)) := by simpa [hm,h] using hf (v,l)
  by_cases hv : v ∈ P t
  · simpa [hv] using hcross j
  simpa [hv] using direct_at a b hb g v t f ha hcross ((hk v).2 t h hv) j

#print axioms scheduled_tours

end
end RailBridge
