import RailWalkBudget

/-!
# Unit edges in a list of walks

Each walk contains all unit edges. This condition is sufficient for chord insertion at a fractional corner.
-/

namespace ChordLift

open Finset FractionalCuts RailBridge.Subdivision

noncomputable section

variable {V : Type} [Fintype V]

structure Cover (x : V → V → ℝ) (k : ℕ) (f : Fin (3*k) → V → V → ℕ) : Prop where
  symm : ∀ j u v, f j u v = f j v u
  cut : ∀ j g, PathSubtour.Nonconstant g → 2 ≤ railCut (f j) g ∧ Even (railCut (f j) g)
  bound : ∀ u v, ((∑ j, f j u v : ℕ) : ℝ) ≤ 4 * k * x u v
  unit : ∀ j u v, x u v = 1 → 0 < f j u v

def Covered (x : V → V → ℝ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ f, Cover x k f

theorem Covered.budget {x : V → V → ℝ} (h : Covered x) :
    ∃ k : ℕ, 0 < k ∧ WalkBudget x k := by
  obtain ⟨k,hk,f,hf⟩ := h
  exact ⟨k,hk,f,hf.symm,hf.cut,hf.bound⟩

#print axioms Covered.budget

end
end ChordLift
