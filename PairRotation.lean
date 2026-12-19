import PairCut

/-!
# The triangle permutation after compression

Each end of a chain has a unique mark on a triangle.
The next mark on that triangle defines the rotation of the compressed graph.
-/

namespace RailBridge

open Finset

variable {V B : Type} [Fintype V] [Fintype B]

theorem pair_rotation (a : Equiv.Perm (V × Bool))
    (ha : ∀ p, p.1 ≠ (a p).1)
    (h4 : ∀ g : V → Bool, PathSubtour.Nonconstant g →
      4 ≤ (univ.filter fun p : V × Bool => g p.1 ≠ g (a p).1).card)
    (hshape : ∀ p, a (a p) = p ∨ a (a (a p)) = p)
    (j : V × Bool → B × Bool) (i : B × Bool → V × Bool)
    (hj : ∀ p, j (twin p) = twin (j p))
    (hd : ∀ p, a (a p) = p → j (a p) = twin (j p))
    (hi : ∀ p, a (a (i p)) ≠ i p)
    (hji : ∀ p, j (i p) = p)
    (hij : ∀ p, a (a p) ≠ p → i (j p) = p) :
    ∃ R : Equiv.Perm (B × Bool), (∀ p, a (i p) = i (R p)) ∧
      (∀ p, p.1 ≠ (R p).1) ∧
      (∀ g : B → Bool, PathSubtour.Nonconstant g →
        4 ≤ (univ.filter fun p : B × Bool => g p.1 ≠ g (R p).1).card) ∧
      (∀ p, R (R (R p)) = p) := by
  let f := fun p => j (a (i p))
  have hf (p) : i (f p) = a (i p) := hij _ (fun h => hi p (a.injective h))
  have h₃ (p) : f (f (f p)) = p := by
    change j (a (i (f (f p)))) = p
    rw [hf, hf, (hshape _).resolve_left (hi p), hji]
  let R : Equiv.Perm (B × Bool) := ⟨f, f ∘ f, h₃, h₃⟩
  have hr (p) : a (i p) = i (R p) := (hf p).symm
  have hcut := pair_cut a R j i hj hd hji hij hr h4
  refine ⟨R, hr, pair_no_loop R hcut h₃ ?_, hcut, h₃⟩
  intro p h
  apply ha (i p)
  rw [hr, h]

#print axioms pair_rotation

end RailBridge
