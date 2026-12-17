import TwinRelabel
import FiniteRestriction
import InvariantTrace

/-!
# Support on a permutation of pairs

A permutation of blocks of size two has positive sign. On such placements, a function
with support in a small set depends only on the positions of the related blocks.
-/

namespace EquivariantPSD
open Equiv EvenMoves PathSplitSquares Finset

noncomputable section
variable {V K Ω : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]

/-- The action of a change of vertex labels on placements. -/
def relabel (V K : Type) : Perm V →* Perm (V ≃ K) where
  toFun g := equivCongr g (Equiv.refl K)
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

/-- On double placements, small support implies small degree. -/
theorem twin_restriction (D : DegreeSystem Ω) (q k : ℕ) (p : Ω → (V ≃ K))
    (h : ∀ v j, (fun ω => if p ω v = j then (1 : ℝ) else 0) ∈ D.space q)
    (S : Finset (V × Bool)) (hS : S.card ≤ 4*k) (f : (V × Bool ≃ K × Bool) → ℝ)
    (hf : ∀ g ∈ stabilizer S, ∀ x, f (relabel _ _ g x) = f x) :
    f ∘ (fun ω => prodCongr (p ω) (Equiv.refl Bool)) ∈ D.space (4*k*q) := by
  refine D.mono (Nat.mul_le_mul_right q ((card_image_le (f := Prod.fst) (s := S)).trans hS)) ?_
  apply degree_restriction D q (fun ω v => p ω v) h (S.image Prod.fst)
  intro x y hxy
  let r : Perm V := (p x).trans (p y).symm
  let g : Perm (V × Bool) := prodCongr r (Equiv.refl Bool)
  have hg : g ∈ stabilizer S := by
    refine ⟨even_twins r,?_⟩
    rintro ⟨v,s⟩ hv
    have he := hxy v (mem_image_of_mem Prod.fst hv)
    change ((p y).symm (p x v),s) = (v,s)
    rw [he,symm_apply_apply]
  have he : relabel _ _ g (prodCongr (p x) (Equiv.refl Bool)) = prodCongr (p y) (Equiv.refl Bool) := by
    ext ⟨v,s⟩
    · change p x ((p x).symm (p y v)) = p y v
      rw [apply_symm_apply]
    · rfl
  exact (hf g hg _ |>.symm).trans (congrArg f he)

#print axioms twin_restriction
end
end EquivariantPSD
