import ThreeMarks
import LabelRank

/-!
# Two bit labels on the edges

The three rows are the two bits and their sum modulo two.
The component labels of the six classes must be independent modulo constants.
-/

namespace RailBridge.Paired
open Finset
noncomputable section

variable {V E : Type} [DecidableEq V] [Fintype E]

structure LocalTriple (g : E → V × V) (s t : V) (A B : V → E)
    (x : Fin 3 → E → Bool) : Prop where
  even : ∀ i, Parity g (x i)
  xor_eq : ∀ d, x 2 d = (x 0 d ^^ x 1 d)
  mark : ∀ v, x 0 (A v) ≠ x 0 (B v) ∨ x 1 (A v) ≠ x 1 (B v)
  live : ∀ i c, ∃ d ∈ star g s, x i d = c
  mono : ∃ i c, ∀ d ∈ star g t, x i d = c

structure IndependentTriple (g : E → V × V) (s t : V) (A B : V → E)
    (x : Fin 3 → E → Bool) : Prop extends LocalTriple g s t A B x where
  labels : Separates g (fun j : Fin 3 × Bool => color (x j.1) j.2)
    (fun (_ : Unit) _ => (1 : ZMod 2))

def IndependentMarks (g : E → V × V) [DecidableEq E] : Prop :=
  ∀ s t, s ≠ t → (star g s ∩ star g t).Nonempty →
    ∀ A B : V → E, (∀ v, A v ∈ star g v ∧ B v ∈ star g v ∧ A v ≠ B v) →
    ∃ x, IndependentTriple g s t A B x

variable {g : E → V × V} {s t : V} {A B : V → E} {x : Fin 3 → E → Bool}

omit [Fintype E] in
theorem xor_unique_agreement (hx : ∀ d, x 2 d = (x 0 d ^^ x 1 d))
    {a b : E} (hm : x 0 a ≠ x 0 b ∨ x 1 a ≠ x 1 b)
    {i k : Fin 3} (hi : x i a = x i b) (hk : x k a = x k b) :
    i = k := by
  have hrow (d : E) (j : Fin 3) :
      x j d = ![x 0 d,x 1 d,x 0 d ^^ x 1 d] j := by
    fin_cases j
    · rfl
    · rfl
    · exact hx d
  have one : ∀ a b c d : Bool, ∀ i k : Fin 3,
      (![a,b,a ^^ b] i = ![c,d,c ^^ d] i) →
      (![a,b,a ^^ b] k = ![c,d,c ^^ d] k) →
      (a ≠ c ∨ b ≠ d) → i = k := by decide
  exact one (x 0 a) (x 1 a) (x 0 b) (x 1 b) i k
    (by rw [← hrow,← hrow]; exact hi) (by rw [← hrow,← hrow]; exact hk) hm

end
end RailBridge.Paired
