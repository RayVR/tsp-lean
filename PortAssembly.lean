import OpenPairCore

/-!
# Replace a label by a shore with two terminals

The label `none` gives the two free terminals.
Each other label has a graph. The two ports attach to its two terminals.
-/

namespace RailBridge.TwoPort
open Finset

variable {I : Type} {V E : I → Type}
  (R : Equiv.Perm (Option I × Bool)) (g : ∀ i, E i → V i × V i)
  (a : ∀ i, Bool → V i)

abbrev Sites (V : I → Type) := Bool ⊕ Sigma V
abbrev Arcs (E : I → Type) := (Option I × Bool) ⊕ Sigma E

def terminal (a : ∀ i, Bool → V i) : Option I × Bool → Sites V
  | (none,b) => .inl b
  | (some i,b) => .inr ⟨i,a i b⟩

def assembly : Arcs E → Sites V × Sites V
  | .inl p => (terminal a p, terminal a (R p))
  | .inr ⟨i,e⟩ => (.inr ⟨i,(g i e).1⟩,.inr ⟨i,(g i e).2⟩)

/-- Keep all core arcs in S and all the selected edges of each piece. -/
def combined (S : Finset (Option I × Bool)) (A : ∀ i, Finset (E i)) [Fintype I] :
    Finset (Arcs E) :=
  S.disjSum (univ.sigma A)

variable [Fintype I]

theorem combined_sum (S : Finset (Option I × Bool)) (A : ∀ i, Finset (E i))
    {M : Type} [AddCommMonoid M] (w : Arcs E → M) :
    ∑ e ∈ combined S A, w e =
      (∑ p ∈ S, w (.inl p)) + ∑ i, ∑ e ∈ A i, w (.inr ⟨i,e⟩) := by
  simp [combined, Finset.sum_sigma]

#print axioms combined_sum

end RailBridge.TwoPort
