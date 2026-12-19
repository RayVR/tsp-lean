import CyclePairConnector
import CyclePairLabels

/-!
# The binary step for arbitrary child orders

Only the order at the new boundary is free.
The two children keep all four port labels.
-/
namespace CutParityLaw

open Finset

noncomputable section


theorem two_children {I B : Type} [Fintype I] [Fintype B]
    {u : Fin 4 → I × Fin 4} {e : B → (I × Fin 4) × (I × Fin 4)}
    (hi : Fintype.card I = 2) (hu : Function.Bijective (pinList u e))
    (hl : ∀ b, (e b).1.1 ≠ (e b).2.1) :
    ∃ σ : Equiv.Perm (Fin 4), Connector (u ∘ σ) e := by
  obtain ⟨η,β,ρ,σ,hρ,hr,he⟩ := Cycle.labels hi hu hl
  exact ⟨σ,(Cycle.connector ρ hρ).transfer η β hr he⟩

#print axioms two_children

end
end CutParityLaw
