import CyclePairOrder
import CyclePairPins
import ConnectorTransport

/-!
# Two-child substitution

At each child, keep the exceptional diagonal out of the specified split.
Each link has the same parity at its two ends. This includes the double edges.
-/
namespace CutParityLaw.Cycle

open Finset

noncomputable section

variable (ρ : Fin 2 → Equiv.Perm (Fin 4))

def position : Fin 2 × Fin 4 ≃ Fin 2 × Fin 4 :=
  ⟨fun p => (p.1,ρ p.1 p.2),fun p => (p.1,(ρ p.1).symm p.2),
    by intro p; simp,by intro p; simp⟩

def bridges (b : Bool) : (Fin 2 × Fin 4) × (Fin 2 × Fin 4) :=
  (position ρ (link b).1,position ρ (link b).2)

/-- The root order can align with the split required at each child. -/
theorem connector (hh : ∀ i, (ρ i 0 = 0 ∨ ρ i 0 = 1) ↔ ¬ (ρ i 3 = 0 ∨ ρ i 3 = 1)) :
    Connector (position ρ ∘ ends) (bridges ρ) := by
  have hb : Function.Bijective (pinList (position ρ ∘ ends) (bridges ρ)) := by
    have heq : pinList (position ρ ∘ ends) (bridges ρ) = position ρ ∘ pinList ends link := by
      funext p
      rcases p with j | ⟨b,_|_⟩ <;> rfl
    rw [heq]
    exact (position ρ).bijective.comp pins_once
  intro k
  choose t w hw ht he using fun i => pair_reorder k i (ρ i) (hh i)
  refine ⟨PairSample,inferInstance,pairWeight k,pairParent k,fun x i => t i x,
    fun x => pairUse k x 1,fun x => by simp [pairWeight],pair_root k,
    fun i => ⟨w i,hw i,ht i⟩,fun x => link_connected k x,?_,pair_bound k⟩
  intro x
  apply pin_balance hb
  · intro j
    exact (he (ends j).1 x (ends j).2).trans (outer_bits k x j)
  · intro b
    exact ⟨(congrArg Bool.toNat (he (link b).1.1 x (link b).1.2)).trans (inner_bits k x b).1,
      (congrArg Bool.toNat (he (link b).2.1 x (link b).2.2)).trans (inner_bits k x b).2⟩

#print axioms connector

end
end CutParityLaw.Cycle
