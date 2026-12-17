import Mathlib.GroupTheory.Perm.Sign

/-!
# Even permutations on `V × Bool`

A permutation on the first component of `V × Bool` gives an even permutation on the product.
-/

namespace EvenMoves
open Equiv

/-- A permutation on `V` that moves the first component of `V × Bool` has sign `1`. -/
theorem even_twins {V : Type} [Fintype V] [DecidableEq V] (g : Equiv.Perm V) :
    Equiv.Perm.sign (Equiv.prodCongr g (Equiv.refl Bool) : Equiv.Perm (V × Bool)) = 1 := by
  have h : (Equiv.prodCongr g (Equiv.refl Bool) : Equiv.Perm (V × Bool)) =
      Equiv.prodCongrLeft (fun _ : Bool => g) := by
    ext ⟨v, b⟩ <;> rfl
  rw [h, Equiv.Perm.sign_prodCongrLeft, Finset.prod_const, Finset.card_univ,
    Fintype.card_bool, Int.units_sq]

#print axioms even_twins

end EvenMoves
