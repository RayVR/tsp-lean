import JoinIncidence
import ParityTour
import ParityMetric

/-!
# Simultaneous substitution at all vertices

Each vertex has a nonempty set of ports. External edges can use the same port.
Each region has a connected graph for each even set of ports with odd incidence.
-/

namespace RailBridge.Join

open Finset TSPRealTours

noncomputable section

variable {k : ℕ} {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {W : V → Type} [∀ v, Fintype (W v)] [∀ v, DecidableEq (W v)]
    {g : E → V × V}

/-- An external edge joins the specified ports in two regions. -/
def external (g : E → V × V) (t : E → Fin k × Fin k)
    (a : ∀ v, Fin k → W v) (e : E) : (Σ v, W v) × (Σ v, W v) :=
  (⟨(g e).1, a _ (t e).1⟩, ⟨(g e).2, a _ (t e).2⟩)

/-- Replace each vertex with a graph. Keep the identity of each external edge. -/
def expansion {V E : Type} {k : ℕ} (g : E → V × V) (t : E → Fin k × Fin k)
    (W D : V → Type) (d : ∀ v, D v → W v × W v) (a : ∀ v, Fin k → W v) :
    E ⊕ (Σ v, D v) → (Σ v, W v) × (Σ v, W v)
  | .inl e => external g t a e
  | .inr ⟨v, e⟩ => (⟨v, (d v e).1⟩, ⟨v, (d v e).2⟩)

/-- A local graph supplies all odd ports and connects all cities. -/
def local_bound {X : Type} (a : Fin k → X) (c : X → X → ℝ) (b : ℝ) : Prop :=
  ∀ M : Finset (Fin k), Even M.card →
    ∃ (D : Type) (_ : Fintype D) (d : D → X × X), Connected d univ ∧
      (∀ f : X → ZMod 2, (∑ i, (f (d i).1 + f (d i).2)) = ∑ x ∈ M, f (a x)) ∧
      (∑ i, c (d i).1 (d i).2) ≤ b

theorem expanded_walk [NeZero k] [Nontrivial (Σ v, W v)]
    (g : E → V × V) (t : E → Fin k × Fin k) (a : ∀ v, Fin k → W v)
    (hconn : Connected g univ)
    (heven : ∀ f : V → ZMod 2, (∑ e, (f (g e).1 + f (g e).2)) = 0)
    (r : Σ v, W v) (c : (Σ v, W v) → (Σ v, W v) → ℝ)
    (hs : ∀ i j, c i j = c j i) (hd : ∀ i, c i i = 0)
    (htri : ∀ i j k, c i k ≤ c i j + c j k) (b : V → ℝ)
    (hb : ∀ v, local_bound (a v) (fun x y => c ⟨v,x⟩ ⟨v,y⟩) (b v)) :
    ∃ l, IsTour r l ∧ pathCost c r l r ≤
      (∑ e, c (external g t a e).1 (external g t a e).2) + ∑ v, b v := by
  classical
  obtain ⟨M, hM, he⟩ := port_masks g t heven
  choose D hD d hc hp hw using fun v => hb v (M v) (hM v)
  letI : ∀ v, Fintype (D v) := hD
  let z := expansion g t W D d a
  have even (f : (Σ v, W v) → ZMod 2) :
      (∑ e, (f (z e).1 + f (z e).2)) = 0 := by
    simp only [z, Fintype.sum_sum_type, Fintype.sum_sigma, expansion, external]
    rw [he (fun v p => f ⟨v, a v p⟩)]
    have h (v) := hp v (fun x => f ⟨v, x⟩)
    simp_rw [h]
    exact zmod_two_double _
  have conn (f : (Σ v, W v) → Bool)
      (hf : ∀ e, f (z e).1 = f (z e).2) : ∀ i j, f i = f j := by
    have hloc (v) (x y : W v) : f ⟨v, x⟩ = f ⟨v, y⟩ :=
      hc v (fun p => f ⟨v, p⟩) (fun j _ => hf (.inr ⟨v, j⟩)) x y
    have hout (u v) : f ⟨u, a u 0⟩ = f ⟨v, a v 0⟩ := by
      apply hconn (fun x => f ⟨x, a x 0⟩)
      intro e _
      exact (hloc _ _ _).trans ((hf (.inl e)).trans (hloc _ _ _))
    rintro ⟨u,x⟩ ⟨v,y⟩
    exact (hloc _ _ _).trans ((hout u v).trans (hloc _ _ _))
  obtain ⟨l, hl, hcost⟩ := parity_tour r z even conn
  refine ⟨l, hl, (hcost c hs hd htri).trans ?_⟩
  simp only [z, Fintype.sum_sum_type, Fintype.sum_sigma, expansion]
  exact add_le_add le_rfl (sum_le_sum fun v _ => hw v)

#print axioms expanded_walk

end
end RailBridge.Join
