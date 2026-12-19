import KFiveConnector
import ShoreReplacement
import ShoreSubstitution

/-!
# Four arbitrary shores at a complete block

Each of the six internal edges connects a specified pair of ports.
Each level can use a different order of the ports.
-/
namespace CutParityLaw.KFive

open Finset

noncomputable section

variable (ρ : Fin 4 → Equiv.Perm (Fin 4))

theorem regular : RegularShore (lower (inner ρ)) (Prod.fst ∘ rootPorts ρ) := by
  change RegularShore pair id
  refine ⟨distinct,?_,?_⟩
  · intro v f hf
    have he (u) : f u = decide (u = v) := by rw [Bool.eq_iff_iff]; simp [hf]
    rw [funext he]
    decide +revert
  · intro f hf
    have ht : ∀ a b c d : Bool, (a ∨ b ∨ c ∨ d) →
        4 ≤ outlet pair id ![a,b,c,d] := by decide
    have hg : ![f 0,f 1,f 2,f 3] = f := by ext i; fin_cases i <;> rfl
    rw [← hg]
    apply ht
    obtain ⟨i,hi⟩ := hf
    fin_cases i <;> simp_all

theorem substitute {V E : Fin 4 → Type} [∀ i, Fintype (E i)]
    {a : ∀ i, Fin 4 → V i} {g : ∀ i, E i → V i × V i}
    (hs : ∀ i, RegularShore (g i) (a i) ∧ Shore (g i) (a i)) :
    RegularShore (join g a (inner ρ)) (locate a ∘ rootPorts ρ) ∧
    Shore (join g a (inner ρ)) (locate a ∘ rootPorts ρ) :=
  ⟨(regular ρ).substitute (pins_once ρ) (fun i => (hs i).1),
   (connector ρ).substitute (fun i => (hs i).2)⟩

#print axioms regular
#print axioms substitute

end
end CutParityLaw.KFive
