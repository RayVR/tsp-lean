import CornerAverages
import BridgeExchange

/-!
# Connected graphs with four boundary edges

A shore has four attachment vertices. The vertices can coincide.
An internal multigraph must connect all vertices of the shore.
Its degree at each vertex has the parity specified by the boundary edges there.
-/
namespace CutParityLaw

open Finset

noncomputable section

open RailBridge

variable {V E : Type} [Fintype E]

/-- Number of odd boundary edges with an end of color one. -/
def pins (p : Pattern) (z : Fin 4 → Bool) : ℕ :=
  ∑ j, if z j then (parity p j).toNat else 0

/-- Multiplicity of a cut in the internal graph. -/
def crossing (g : E → V × V) (m : E → ℕ) (z : V → Bool) : ℕ :=
  ∑ e, if z (g e).1 ≠ z (g e).2 then m e else 0

def price (c : E → ℝ) (m : E → ℕ) : ℝ := ∑ e, c e * m e

/-- The cut parity includes the four exterior incidences. -/
structure Fills (g : E → V × V) (a : Fin 4 → V) (p : Pattern) (m : E → ℕ) : Prop where
  connected : Connected g (univ.filter fun e => 0 < m e)
  even : ∀ z, Even (crossing g m z + pins p (z ∘ a))

/-- One response for each pattern suffices for the three corner distributions. -/
def Shore (g : E → V × V) (a : Fin 4 → V) : Prop :=
  ∀ c : E → ℝ, (∀ e, 0 ≤ c e) →
    ∃ m : Pattern → E → ℕ, (∀ p, Fills g a p (m p)) ∧
      ∀ k, mean (corner k) (fun p => price c (m p)) ≤ 2 / 3 * ∑ e, c e

theorem pins_constant (p : Pattern) (b : Bool) : Even (pins p (fun _ => b)) := by
  simp only [pins,Fin.sum_univ_four,Nat.even_iff]
  decide +revert

theorem singleton : Shore (fun e : Empty => e.elim : Empty → Unit × Unit)
    (fun _ => ()) := by
  intro c _
  refine ⟨fun _ _ => 0,fun p => ⟨?_,?_⟩,?_⟩
  · intro z _ i j
    rw [Subsingleton.elim i j]
  · intro z
    simpa only [crossing,Fintype.sum_empty,zero_add,Function.comp_def] using pins_constant p (z ())
  intro k
  simp [price,mean]

variable {I B : Type} [Fintype I] [Fintype B]

/-- The internal edges between children without port labels. -/
def lower (e : B → (I × Fin 4) × (I × Fin 4)) (b : B) : I × I :=
  ((e b).1.1,(e b).2.1)

/-- A local distribution for one input corner. The color equation checks all incidences. -/
structure Rule (u : Fin 4 → I × Fin 4) (e : B → (I × Fin 4) × (I × Fin 4))
    (k : Fin 3) {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) (r : Ω → Pattern)
    (t : Ω → I → Pattern) (m : Ω → B → ℕ) : Prop where
  nonneg : ∀ x, 0 ≤ μ x
  root : Projects μ r (corner k)
  outputs : ∀ i, ∃ w, Projects μ (fun x => t x i) w ∧
    Complementary w ∧ FeasibleRegion w ∧ xorMass w 0 3 ≤ 2 / 3
  connected : ∀ x, Connected (lower e) (univ.filter fun b => 0 < m x b)
  even : ∀ x (f : I × Fin 4 → Bool),
    Even ((∑ i, pins (t x i) (fun j => f (i,j))) + (crossing e (m x) f + pins (r x) (f ∘ u)))
  bound : ∀ b, ∑ x, μ x * (m x b : ℝ) ≤ 2 / 3

/-- A distribution of responses realizes one specified input law. -/
def HasRule (u : Fin 4 → I × Fin 4) (e : B → (I × Fin 4) × (I × Fin 4))
    (k : Fin 3) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (μ : Ω → ℝ) (r : Ω → Pattern)
    (t : Ω → I → Pattern) (m : Ω → B → ℕ), Rule u e k μ r t m

/-- Each corner has a finite distribution of connected internal graphs. -/
def Connector (u : Fin 4 → I × Fin 4) (e : B → (I × Fin 4) × (I × Fin 4)) : Prop :=
  ∀ k, HasRule u e k

#print axioms pins_constant
#print axioms singleton

end
end CutParityLaw
